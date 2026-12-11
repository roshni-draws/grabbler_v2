#!/usr/bin/env python3
"""Build the puzzle sets for Tumble (hub-word design, no letter giveaway).

Run with:  python3 -I tools/build_sets.py            (recompute valid words for the fixed sets)
      or:  python3 -I tools/build_sets.py --search   (search for new sets)

Each set has one fixed answer (the hub word) plus five partner words. Cube i's
faces are the i-th letters of the six words.

Rules every published set meets:
  * every cube shows at least 4 distinct letters, and the answer's letter is
    never the single most frequent letter on its cube (it ties or is beaten);
  * every answer position is covered by a partner (same letter, same position);
  * at least MIN_VALID real six-letter words can be spelled (hidden words included),
    with decoys limited to familiar words;
  * every word is exactly six lowercase letters a-z; no blocklisted word is spellable.

Why the partners overlap the answer by 2,1,1,1,1: if two partners shared the
answer's letter at the same position, that cube would hold it three times, and
"not the most frequent" would then need another letter three times, leaving only
two distinct letters. So each position is covered by exactly one partner, the
overlaps sum to 6, and with five partners that means one overlaps by 2 and four
by 1. Each cube then reads answer x2, decoy x2, single, single.

Steps: load six-letter dictionary words; ask the macOS spell-checker which are
common and how familiar (cached in tools/.lexicon_cache.json); for each hub,
search partners under the rules above, maximising valid words and familiarity;
check the blocklist; write tools/sets.json and the PUZZLE_SETS block in index.html.
"""
import itertools, json, math, os, random, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DICT = "/usr/share/dict/words"
CACHE = os.path.join(ROOT, "tools", ".lexicon_cache_v3.json")

# Hub answers to try, in daily order. Day 0 (2026-12-10) is the first set kept.
HUBS = ["palace", "garden", "silver", "candle", "market", "winter", "bottle",
        "ribbon", "castle", "pirate", "butter", "rocket", "pepper", "mother",
        "button", "summer", "parrot", "hammer", "letter", "master", "copper",
        "dinner", "basket", "carpet", "salmon", "turtle", "pocket", "border",
        "barrel", "wonder", "pencil", "ladder", "kitten", "sister", "tender"]
MAX_SETS = 14
# The published puzzles, kept fixed so the daily order never changes. Each entry is
# [answer, partner1..partner5]. Run with --search to look for new sets instead.
PINNED = [
    ["palace", "create", "pretty", "warmer", "boldly", "clutch"],
    ["letter", "sliver", "luxury", "feisty", "future", "piston"],  # day 1 (2026-12-11); replaced enigma (no enigma set leaves real stepping stones)
    ["silver", "sailor", "little", "mellow", "larvae", "forget"],
    ["candle", "temple", "cotton", "dating", "senior", "sudden"],
    ["market", "badger", "middle", "borrow", "fickle", "plight"],
    ["winter", "wiggle", "bundle", "poetry", "pallet", "dollar"],
    ["bottle", "matter", "budget", "policy", "easily", "ensure"],
    ["ribbon", "gallon", "remove", "bitter", "tablet", "tumble"],
    ["castle", "bobble", "cowboy", "latest", "fisher", "better"],
    ["pepper", "pallet", "settle", "gaping", "simple", "dollar"],
    ["mother", "ladder", "medium", "police", "little", "highly"],
    ["button", "matter", "binder", "cuddle", "follow", "modern"],
    ["summer", "senior", "cuddle", "family", "normal", "cancel"],
    ["hammer", "sailor", "highly", "bumble", "submit", "toilet"],
]
MIN_VALID = 30          # spellable real words per set, hidden words included
STEP_MIN = 4            # familiar stepping-stone words each partner's green pattern must leave
STEP_RANK = 20          # "familiar" for stepping stones: curated, or a top-20 completion of its 3-letter prefix
OVERLAPS = (2, 1, 1, 1, 1)  # forced by the giveaway rule; see the docstring
SEARCH_BUDGET = int(os.environ.get('BUDGET', '60000'))   # complete partner sets examined per hub
WORD_RE = re.compile(r"^[a-z]{6}$")

# Real but unappealing or uncommon-feeling words never used as hidden words.
AVOID = set('phlegm sienna acumen gluten tattoo bummer isthmi puisne gnomon zoster'.split())

# Hand-picked everyday words; partners from here are preferred.
CURATED = set('''
garden planet silver candle window basket bottle castle copper cotton dinner doctor family finger flower
forest friend frozen golden guitar hammer helmet hunter island jacket jungle kitten ladder letter lizard
market meadow mirror monkey mother number orange parrot pencil pepper pickle pillow pirate pocket potato
puzzle rabbit rocket saddle salmon simple singer sister smooth spider spring summer sunset tablet tennis
ticket tomato turtle valley violin walnut winter wizard yellow zipper anchor autumn banana beacon bridge
bubble butter camera carpet cherry circle cookie dragon engine falcon fabric farmer gentle ginger hollow
honest insect kettle marble meteor mitten muffin napkin needle noodle oyster paddle palace pastry pebble
pigeon plenty pretty purple riddle ribbon shadow silent sketch socket stripe tender thirst timber toffee
travel trophy tunnel velvet voyage waffle walrus wander warmth weekly wicked willow wonder breeze cactus
canyon carrot cheese cloudy comedy crayon custom dancer donkey eleven empire famous fiddle frosty gravel
harbor hockey humble jersey kernel launch legend locket lumber magnet mellow mighty minute moment narrow
nickel nimble oxygen pantry parade pardon peanut people picnic powder radish random reason recipe rescue
rhythm rubber rustic safari salute sample shovel signal sleepy slider spirit splash sponge sprout squash
stream street string studio summit switch symbol talent teapot temple thread throne tongue toucan unlock
useful vanish vessel violet visual wallet wiggle winner wobble wombat zigzag beetle bonnet bounce button
cavern circus coffee cosmic desert dollar escape galaxy hermit jumble lagoon mosaic nectar nugget prince
rascal ripple stitch tumble tuxedo yogurt police malice parade palate salad ballet bullet bucket mallet
pallet battle cattle kitten mitten bitter better letter matter hammer hamper damper camper banner dinner
manner tanner winner summer simmer dimmer hummer bottle settle kettle little middle cuddle muddle puddle
saddle candle handle bundle tunnel funnel kennel rocket pocket locket socket jacket racket ticket wicket
basket casket gasket carpet target garlic harbor barber carton cartel castle hustle rustle muscle tickle
pickle tackle buckle heckle silver sliver shiver liver river cancer dancer lancer answer bakery pantry
sultry carrot parrot barrel barren garnet hornet cobalt corner border sister mister master faster pastor
poster roster toaster planet palate parent patent potent lament cement moment parcel pencil pastel pastry
'''.split())
BLOCK = set("""
faggot fagged nigger niggas nigga wanker wankers bitchy bitches fucker fucked
fuckup shitty shited pissed pisser titty titties boners humped hooker whores
whored retard spazzy spazes cunted cuntly dickey dildos dykish dyking rapist
raping molest incest gaysex coitus semens sodomy sodomie skanky sluts slutty
bimbos negros negroe kaffir coolie gringo honkey honkie redskin wetback chinks
gypped gyppos pornos jizzed queefs tranny twinks peckers pecker cocked cocker
""".split())

def load_dict():
    words = set()
    with open(DICT, encoding="utf-8", errors="ignore") as f:
        for line in f:
            w = line.strip()
            if WORD_RE.match(w):
                words.add(w)
    return words

# For each word: [known, rank, n, listed].
#   known: 1 if the macOS spell-checker accepts the word as typed (lowercase), so
#          names it only accepts capitalised (paris, london) count as unknown;
#   listed: 1 if the system's word-completion list offers it for its 4-, 5- or
#          6-letter prefix. That list is everyday vocabulary, so it is the light
#          familiarity filter for decoys (curated words always pass too);
#   rank:  position among completions of its 3-letter prefix (99 = not listed),
#          a familiarity signal used only to choose partners;  n: that list's length.
# (An earlier version tested "known" by looking for the word among completions of
#  its own spelling, which misses many ordinary words such as "bullet".)
JXA = r"""
ObjC.import('AppKit');ObjC.import('Foundation');
function run(argv){
 const txt=ObjC.unwrap($.NSString.stringWithContentsOfFileEncodingError(argv[0],4,null));
 const sc=$.NSSpellChecker.sharedSpellChecker; sc.setLanguage('en'); const cache={}; const out=[];
 const comp=p=>{if(!(p in cache))cache[p]=ObjC.deepUnwrap(sc.completionsForPartialWordRangeInStringLanguageInSpellDocumentWithTag($.NSMakeRange(0,p.length),$(p),'en',0))||[];return cache[p]};
 for(const w of txt.split('\n')){ if(!w) continue;
  const known=sc.checkSpellingOfStringStartingAt($(w),0).location>=w.length?1:0;
  const l3=comp(w.slice(0,3)), a=l3.indexOf(w);
  const listed=[6,5,4].some(n=>comp(w.slice(0,n)).indexOf(w)>=0)?1:0;
  out.push(w+' '+known+' '+(a>=0?a:99)+' '+l3.length+' '+listed); }
 return out.join('\n');
}
"""

def lexicon(words):
    if os.path.exists(CACHE):
        try:
            data = json.load(open(CACHE))
            if set(data) >= set(words):
                return data
        except Exception:
            pass
    if sys.platform != "darwin":
        return None
    with tempfile.TemporaryDirectory() as d:
        js, lst = os.path.join(d, "c.js"), os.path.join(d, "w.txt")
        open(js, "w").write(JXA)
        open(lst, "w").write("\n".join(sorted(words)) + "\n")
        try:
            out = subprocess.run(["osascript", "-l", "JavaScript", js, lst],
                                 capture_output=True, text=True, timeout=1800)
        except Exception:
            return None
        if out.returncode != 0:
            return None
    data = {p[0]: [int(p[1]), int(p[2]), int(p[3]), int(p[4])] for p in (l.split() for l in out.stdout.splitlines() if len(l.split()) == 5)}
    json.dump(data, open(CACHE, "w"))
    return data

def overlap(a, b):
    return sum(x == y for x, y in zip(a, b))

def cubes_of(words):
    return ["".join(w[i] for w in words) for i in range(6)]

def product(words):
    p = 1
    for c in cubes_of(words):
        p *= len(set(c))
    return p

def cube_ok(hub, words):
    """>=4 distinct letters and the answer's letter never the single most frequent."""
    for i, c in enumerate(cubes_of(words)):
        cnt = {}
        for ch in c:
            cnt[ch] = cnt.get(ch, 0) + 1
        if len(cnt) < 4:
            return False
        a = cnt[hub[i]]
        if not any(v >= a for ch, v in cnt.items() if ch != hub[i]):
            return False
    return True

def valid_words(words, dictionary, common):
    spell = {"".join(p) for p in itertools.product(*[sorted(set(c)) for c in cubes_of(words)])}
    return {w for w in spell & dictionary if w in common and w not in BLOCK} | set(words)

def stepping(hub, words, valid, familiar):
    """For each partner: (partner, locked pattern, familiar valid words other than the answer and
    the partner that fit the greens that partner leaves). After a partner is guessed those
    cubes lock, so these are the real words still left to try before the answer."""
    out = []
    for p in words[1:]:
        locked = [i for i in range(6) if p[i] == hub[i]]
        pat = "".join(hub[i] if i in locked else "_" for i in range(6))
        fits = sorted(w for w in valid if w not in (hub, p) and w in familiar and all(w[i] == hub[i] for i in locked))
        out.append((p, pat, fits))
    return out

def search(hub, fam, dictionary, common, rnd, familiar=frozenset()):
    """One partner covers two answer positions, four partners cover one each.
    At every position the four non-covering partners must form one pair plus two
    singles (none equal to the answer's letter), so each cube reads 2,2,1,1."""
    pool = [w for w in fam if w != hub]
    two = [w for w in pool if overlap(w, hub) == 2]
    one = {i: [w for w in pool if overlap(w, hub) == 1 and w[i] == hub[i]] for i in range(6)}
    cache = {}
    def n_valid(words):
        key = tuple(sorted(words))
        if key not in cache:
            cache[key] = valid_words(words, dictionary, common)
        return cache[key]
    def partial_ok(chosen):
        # at each position: non-answer letters may repeat at most twice, and at most one pair
        for i in range(6):
            cnt = {}
            for w in chosen:
                if w[i] != hub[i]:
                    cnt[w[i]] = cnt.get(w[i], 0) + 1
            if any(v > 2 for v in cnt.values()) or sum(v == 2 for v in cnt.values()) > 1:
                return False
        return True
    best, best_score, examined = None, None, 0
    rnd.shuffle(two)
    for p0 in two:
        rest = [i for i in range(6) if p0[i] != hub[i]]
        lists = [rnd.sample(one[i], len(one[i])) for i in rest]
        if familiar:
            # steer toward cube letters that spell familiar words fitting p0's greens
            # (those become the stepping stones after p0 is guessed)
            locked = [i for i in range(6) if p0[i] == hub[i]]
            targets = [t for t in familiar if t != hub and t != p0 and all(t[i] == hub[i] for i in locked)]
            if len(targets) < STEP_MIN:
                continue
            wt = lambda w: sum(sum(t[i] == w[i] for t in targets) for i in range(6) if i not in locked) + rnd.random()
            lists = [sorted(l, key=wt, reverse=True) for l in lists]
        if any(not l for l in lists):
            continue
        stack = [(0, [p0])]
        per_p0 = 0
        while stack and per_p0 < SEARCH_BUDGET // max(1, len(two)) + 200:
            k, chosen = stack.pop()
            if k == 4:
                examined += 1; per_p0 += 1
                words = [hub] + chosen
                if len(set(words)) < 6 or not cube_ok(hub, words):
                    continue
                vs = n_valid(words)
                v = len(vs)
                if v < MIN_VALID:
                    continue
                steps = min(len(f) for _, _, f in stepping(hub, words, vs, familiar)) if familiar else STEP_MIN
                if steps < STEP_MIN:
                    continue
                score = min(v, 80) - 3 * sum(fam[w] for w in chosen) + 6 * min(steps, 8)
                if best_score is None or score > best_score:
                    best, best_score = chosen, score
                continue
            for w in lists[k][:int(os.environ.get('WIDTH', '40'))]:
                if w in chosen:
                    continue
                nxt = chosen + [w]
                if partial_ok(nxt):
                    stack.append((k + 1, nxt))
        if examined >= SEARCH_BUDGET:
            break
    return best

def cube_ok_relaxed(hub, words):
    """Relaxed cube rule (set 1): 4 or 5 distinct letters, answer letter never the single most frequent."""
    for i, c in enumerate(cubes_of(words)):
        cnt = {}
        for ch in c:
            cnt[ch] = cnt.get(ch, 0) + 1
        if not 4 <= len(cnt) <= 5:
            return False
        a = cnt[hub[i]]
        if not any(v >= a for ch, v in cnt.items() if ch != hub[i]):
            return False
    return True

def relaxed_search(hub, familiar, famcost, dictionary, common, seconds=240, seed=0):
    """Rules, in priority order: >=30 valid words; every partner leaves >= STEP_MIN_RELAXED familiar
    stepping stones; answer letter never the single most frequent; 4-5 letters per cube; each
    partner overlaps the answer by 1 (two partners can't share a position, or that cube would hold
    the answer's letter three times), so one answer position stays uncovered.
    Local search maximising (min stepping stones, familiarity, valid words)."""
    import time
    rnd = random.Random(seed)
    pool = [w for w in familiar if w != hub and w not in AVOID and not w.endswith("s")]
    one = {i: [w for w in pool if overlap(w, hub) == 1 and w[i] == hub[i]] for i in range(6)}
    words_c = sorted(w for w in dictionary if w in common and w not in BLOCK)
    cache = {}
    def evaluate(ps):
        key = tuple(sorted(ps))
        if key in cache:
            return cache[key]
        words = [hub] + list(ps)
        bad = 0
        for i, c in enumerate(cubes_of(words)):
            cnt = {}
            for ch in c:
                cnt[ch] = cnt.get(ch, 0) + 1
            a = cnt[hub[i]]
            bad += (not 4 <= len(cnt) <= 5) + (not any(v >= a for ch, v in cnt.items() if ch != hub[i]))
        if bad:
            r = (-1000 * bad, 0, 0, None)
        else:
            sets_ = [set(c) for c in cubes_of(words)]
            valid = {w for w in words_c if all(w[i] in sets_[i] for i in range(6))} | set(words)
            steps = [len(f) for _, _, f in stepping(hub, words, valid, familiar)]
            fam_ = -sum(famcost.get(w, 30) for w in ps)
            if len(valid) < MIN_VALID:
                r = (-500 + len(valid), 0, 0, None)
            else:
                r = (min(steps) * 100 + sum(min(x, 6) for x in steps), fam_, len(valid), (valid, steps))
        cache[key] = r
        return r
    best, best_r, t0 = None, None, time.time()
    while time.time() - t0 < seconds:
        u = int(os.environ['U']) if os.environ.get('U') else rnd.randrange(6)   # the uncovered position
        pos = [i for i in range(6) if i != u]
        cur = [rnd.choice(one[i]) for i in pos]
        cur_r = evaluate(cur)
        for _ in range(400):
            k = rnd.randrange(5)
            cand = rnd.choice(one[pos[k]])
            if cand in cur:
                continue
            nxt = cur[:k] + [cand] + cur[k + 1:]
            r = evaluate(nxt)
            if r[:3] >= cur_r[:3] or rnd.random() < 0.02:
                cur, cur_r = nxt, r
            if cur_r[3] and (best_r is None or cur_r[:3] > best_r[:3]):
                best, best_r = list(cur), cur_r
    ranked = sorted(((r[:3], list(k)) for k, r in cache.items() if r[3]), reverse=True)
    return best, best_r, ranked

def main():
    dictionary = load_dict()
    lex = lexicon(dictionary)
    if lex is None:
        sys.exit("needs the macOS spell-checker lexicon to choose familiar partners")
    # common = accepted by the spell-checker as typed, plus curated words. This is a
    # deliberately light filter: names are already excluded because only lowercase
    # dictionary entries are loaded, and an obscure but real word is harmless as an
    # accepted guess, while rejecting an ordinary one (bullet, bomber) is a bug.
    # The 'listed' flag stays in the cache as a stricter option if ever wanted.
    # The system 'en' checker rejects some US spellings (goiter, dueler), so a word the
    # completion list offers ('listed') also counts.
    known = {w for w, (k, r, n, l) in lex.items() if k or l}
    common = known | (CURATED & dictionary)
    familiar = (CURATED & dictionary) | {w for w in known if lex[w][1] < STEP_RANK}
    # familiarity cost (partner choice only): 0 for curated words, else prefix rank
    fam = {}
    for w in common:
        k, r, n, l = lex.get(w, [1, 99, 0, 1])
        if w in AVOID:
            continue
        if w in CURATED:
            fam[w] = 0
        elif r <= 6 and n >= 15 and not w.endswith("s") and not w.endswith("ed"):
            fam[w] = 8 + 2 * r
    pool = sorted(fam)
    rnd = random.Random(2026)
    if "--relaxed" in sys.argv:                # relaxed rules (used for set 1), print, write nothing
        hub = sys.argv[sys.argv.index("--relaxed") + 1]
        secs = int(os.environ.get("SECS", "240"))
        best, r, ranked = relaxed_search(hub, familiar, fam, dictionary, common, secs, int(os.environ.get("SEED", "0")))
        seen = set()
        for score, ps in ranked:
            k = tuple(sorted(ps))
            if k in seen:
                continue
            seen.add(k)
            words = [hub] + ps
            valid = valid_words(words, dictionary, common)
            print(f"score {score}: {words}  overlaps {[overlap(w, hub) for w in ps]}  cubes {cubes_of(words)}"
                  f"  distinct {[len(set(c)) for c in cubes_of(words)]}  valid {len(valid)}")
            for p, pat, f in stepping(hub, words, valid, familiar):
                print(f"      {p}: {pat.upper()} -> {len(f)}: {' '.join(f)}")
            if len(seen) >= int(os.environ.get("TOP", "3")):
                break
        return
    if "--hub" in sys.argv:                    # search one answer, print, write nothing
        hub = sys.argv[sys.argv.index("--hub") + 1]
        assert WORD_RE.match(hub) and hub in dictionary and hub in common, hub
        for seed in range(int(os.environ.get("TRIES", "6"))):
            partners = search(hub, fam, dictionary, common, random.Random(seed), familiar)
            if not partners:
                print(f"seed {seed}: no set found"); continue
            words = [hub] + partners
            cubes = cubes_of(words)
            spellable = {"".join(p) for p in itertools.product(*[sorted(set(c)) for c in cubes])}
            raw = spellable & dictionary | set(words)
            valid = sorted(w for w in raw if (w in words or w in common) and w not in BLOCK)
            print(f"seed {seed}: {words}  overlaps {[overlap(w, hub) for w in partners]}  cubes {cubes}"
                  f"  valid {len(valid)}  blocked {sorted(raw & BLOCK)}  famcost {[fam[w] for w in partners]}")
            for p, pat, f in stepping(hub, words, set(valid), familiar):
                print(f"      {p}: {pat.upper()} -> {len(f)}: {' '.join(f)}")
        return
    sets, dropped, removed = [], [], []
    if "--search" not in sys.argv:
        for words in PINNED:
            hub, partners = words[0], words[1:]
            cubes = cubes_of(words)
            spellable = {"".join(p) for p in itertools.product(*[sorted(set(c)) for c in cubes])}
            raw_valid = spellable & dictionary | set(words)
            bad = sorted((raw_valid & BLOCK) - set(words))
            removed += [(hub, w) for w in bad]       # never accepted as a guess
            valid = sorted(w for w in raw_valid if (w in words or w in common) and w not in BLOCK)
            assert not (set(words) & BLOCK), hub
            assert all(WORD_RE.match(w) for w in words + valid), hub
            assert cube_ok(hub, words), hub
            assert all(any(w[i] == hub[i] for w in partners) for i in range(6)), hub
            assert len(valid) >= MIN_VALID, hub
            sets.append(dict(answer=hub, words=words, cubes=cubes,
                             distinct=[len(set(c)) for c in cubes], product=product(words),
                             valid=valid, overlaps=[overlap(w, hub) for w in partners],
                             obscure_removed=len(raw_valid) - len(valid) - len(bad)))
    for hub in (HUBS if "--search" in sys.argv else []):
        if len(sets) >= MAX_SETS:
            break
        if hub not in common or hub not in fam:
            dropped.append((hub, "hub not a familiar dictionary word")); continue
        partners = search(hub, fam, dictionary, common, rnd, familiar)
        if not partners:
            dropped.append((hub, f"no partner set meets the rules with {MIN_VALID}+ valid words")); continue
        words = [hub] + partners
        cubes = cubes_of(words)
        spellable = {"".join(p) for p in itertools.product(*[sorted(set(c)) for c in cubes])}
        raw_valid = spellable & dictionary | set(words)
        bad = sorted(raw_valid & BLOCK)
        if bad:
            dropped.append((hub, "blocked word(s): " + ", ".join(bad))); continue
        valid = sorted(w for w in raw_valid if w in words or w in common)
        # hard checks
        assert all(WORD_RE.match(w) for w in words + valid), hub
        assert cube_ok(hub, words), hub
        assert all(any(w[i] == hub[i] for w in partners) for i in range(6)), hub
        assert len(valid) >= MIN_VALID, hub
        sets.append(dict(answer=hub, words=words, cubes=cubes,
                         distinct=[len(set(c)) for c in cubes], product=product(words),
                         valid=valid, overlaps=[overlap(w, hub) for w in partners],
                         obscure_removed=len(raw_valid) - len(valid)))

    for i, s in enumerate(sets):
        dec = [w for w in s["valid"] if w not in s["words"]]
        print(f"set {i:2d}: answer {s['answer']}  partners " +
              " ".join(f"{w}({o})" for w, o in zip(s["words"][1:], s["overlaps"])))
        print(f"        cubes {' '.join(s['cubes'])}  distinct {s['distinct']}  product {s['product']}"
              f"  valid {len(s['valid'])} (decoys {len(dec)}, obscure removed {s['obscure_removed']})")
        print(f"        decoys: {' '.join(dec)}")
    for h, why in dropped:
        print("DROPPED", h, "-", why)
    for h, w in removed:
        print("REMOVED blocked word from valid:", h, w)
    print(f"\nStepping stones (familiar valid words left by each partner's greens; need {STEP_MIN}+):")
    for i, st in enumerate(sets):
        rows = stepping(st["answer"], st["words"], set(st["valid"]), familiar)
        ok = all(len(f) >= STEP_MIN for _, _, f in rows)
        print(f"  set {i:2d} {st['answer']:7s} {'PASS' if ok else 'FAIL'}  " +
              "  ".join(f"{p} {pat.upper()} {len(f)}" for p, pat, f in rows))
        st["steps_ok"] = ok

    out = [{"answer": s["answer"], "words": s["words"], "valid": s["valid"]} for s in sets]
    with open(os.path.join(ROOT, "tools", "sets.json"), "w") as f:
        json.dump(out, f, indent=1)
    page = os.path.join(ROOT, "index.html")
    if os.path.exists(page):
        html = open(page, encoding="utf-8").read()
        block = "const PUZZLE_SETS=" + json.dumps(out, separators=(",", ":")) + ";"
        new, n = re.subn(r"/\*SETS\*/.*?/\*END\*/", lambda m: "/*SETS*/" + block + "/*END*/", html, flags=re.S)
        if n == 1:
            open(page, "w", encoding="utf-8").write(new)
            print("updated index.html")
        else:
            print("index.html has no /*SETS*/.../*END*/ block; skipped")

if __name__ == "__main__":
    main()
