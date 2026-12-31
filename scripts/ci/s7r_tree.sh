#!/bin/bash
# s7r_tree.sh SHARDDIR OUT : assemble the S7 certificate tree from the 10 shard artifacts of an s7-cert run, regenerate the seed piece, and (count-mode wconv over every piece, 4 in parallel)
# check every piece digest against data/s7r/plan.tsv, collect the used list ids (LIDS) and the T0 literals of all cluster roots (roots.tsv, as CI_K5L26/roots_gen.sh did for L26).
# SHARDDIR/<k>/shard_<k>.tar (k = 0..9).  Result: OUT/S7 (tree: hdr.txt seed.bin seed.done done.log pieces/ items/), OUT/roots.tsv, OUT/lids.txt.  Run from the repository root.
set -eo pipefail
SH="$1"; OUT="$2"; T="$OUT/S7"; mkdir -p "$T/items" "$T/pieces" "$OUT/w"
WC=rust/wconv/target/release/wconv; ENG=rust/n6c9d/target/release/n6c9d; PAR="$(cat data/s7r/lane_par.txt)"
tar -xf data/s7/items.tar -C "$T/items"
# seed: the engine writes seed.bin and hdr.txt in its first second (checked below by the digest of the seed piece in plan.tsv)
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"; P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
X="5,2:0,3:0,4:-1,5:-2;5,2:0,3:0,4:-1,5:-1;5,2:0,3:0,4:0,5:-1;5,1:0,2:0,3:0,4:-1,5:-3;5,1:0,2:0,3:0,4:-1,5:-2;5,1:0,2:0,3:0,4:-2,5:-4"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
mkdir -p "$OUT/seedrun"
$ENG n=6 D=9 wins=2:-1,2:0,3:-1,3:0,4:-1,4:0,5:0 "il=$P5;$M4;$X" icl=8191 id=S7 $OPT out="$OUT/seedrun" thr=1 cert=1 stop=1 qb=500000 wall=4 > "$OUT/seedrun.log" 2>&1 || true
cp "$OUT/seedrun/seed.bin" "$OUT/seedrun/hdr.txt" "$OUT/seedrun/seed.done" "$T/"
grep '^seed ' "$OUT/seedrun/done.log" > "$T/done.log"
for k in 0 1 2 3 4 5 6 7 8 9; do mkdir -p "$OUT/x$k"; tar -xf "$SH/$k/shard_$k.tar" -C "$OUT/x$k"; cp "$OUT/x$k/pieces/"*.bin "$T/pieces/"; cat "$OUT/x$k/done.log" >> "$T/done.log"; rm -rf "$OUT/x$k"; done
echo "pieces $(ls $T/pieces | wc -l) (264 expected), done lines $(wc -l < $T/done.log) (265 expected)"
[ "$(ls $T/pieces | wc -l)" = 264 ] && [ "$(wc -l < $T/done.log)" = 265 ]
# fields: id status nodes leaves lps ncert cok cfail unproved bad unres ...; `unproved` ($9) is a nonzero engine counter in 25 lines by design (S7_CERT/REPORT.md); bad ($10) and unres ($11) must be 0
awk '$10>0 || $11>0 {print "BADLINE", $0; bad=1} END{exit bad}' "$T/done.log"
# roots wanted per piece: cidx list from clusters.tsv
python3 -I - <<'PY'
import collections
d = collections.defaultdict(list)
for l in open('data/s7r/clusters.tsv'):
    f = l.split('\t'); d[f[1]].append(int(f[2]))
open('out/s7roots_wanted.txt', 'w').write(''.join('%s %s\n' % (p, ','.join(map(str, sorted(v)))) for p, v in sorted(d.items())))
PY
cat out/s7roots_wanted.txt | head -2
# every piece: count mode, digest, LIDS; roots where wanted.  4 in parallel.
one() {
  pid="$1"; pp="$pid"; [ "$pid" = 0000000000000000 ] && pp=seed
  cl=$(awk -v p="$pid" '$1==p{print $2}' out/s7roots_wanted.txt)
  if [ -n "$cl" ]; then extra="t0at=$cl t0dir=$2/w/$pid.d"; else extra=""; fi
  $WC "$3" "$2/w/none" "pieces=$pp" budget=300 from=0 to=0 "par=$PAR" $extra > "$2/w/$pid.log" 2>&1
  grep -q ' errors 0 ' "$2/w/$pid.log"
}
export -f one; export WC PAR
(echo 0000000000000000; ls "$T/pieces" | sed 's/\.bin$//') | xargs -P 4 -I{} bash -c 'one {} '"$OUT $T"
cat "$OUT"/w/*.log | grep '^PIECE' | awk '{print $2, $6, $10}' | sort > "$OUT/digests.txt"
python3 -I - "$OUT" <<'PY'
import sys, re, glob, collections
out = sys.argv[1]
want = {}
for l in open('data/s7r/plan.tsv'):
    for s in l.split('\t')[3].split(';'):
        p, a, b, n, dg = s.split(':'); want[p] = (n, dg)
got = {l.split()[0]: tuple(l.split()[1:]) for l in open(out + '/digests.txt')}
bad = [p for p in want if got.get(p) != want[p]]
print('pieces', len(got), 'planned', len(want), 'digest mismatches', len(bad), bad[:3]); assert not bad and len(got) == len(want)
lids = collections.Counter()
for f in glob.glob(out + '/w/*.log'):
    for l in open(f):
        if l.startswith('LIDS'):
            for x in l.split()[1:]: a, b = x.split(':'); lids[int(a)] += int(b)
open(out + '/lids.txt', 'w').write(' '.join('%d:%d' % kv for kv in sorted(lids.items())) + '\n'); print('LIDS used', dict(sorted(lids.items())))
rows = []
for l in open('data/s7r/clusters.tsv'):
    f = l.split('\t'); pid, c = f[1], int(f[2])
    fs = glob.glob('%s/w/%s.d/c%d_%s_*.qchunk' % (out, pid, c, pid)); assert len(fs) == 1, (pid, c, fs)
    t = open(fs[0]).read().split('\n'); nr = int([x for x in t if x.startswith('rows ')][0][5:]); t0 = [x for x in t if x.startswith('T0 0x')][0][3:]
    rows.append((pid, c, nr, t0))
open(out + '/roots.tsv', 'w').write(''.join('%s\t%d\t%d\t%s\n' % r for r in rows)); print('roots', len(rows))
PY
