#!/bin/bash
# s7r_job.sh CLUSTER SEGS [WORKERS] : one cluster job of the Lean replay of St(6; L22s7) (S7 certificate), derived from m23_job.sh (SPLIT_S7, 2026-12-31).
# Differences to m23_job.sh: the tree directory comes from $TREE (hdr.txt + pieces/ [+ seed.bin]) instead of data/l26/*.tar.xz; the data files come from $DATA (default data/s7r);
# the header is hdrS7 (module LRSpectrumFull.Delta5.N7.M1.S7.HdrS7, compiled here); $LAYOUT = classic | split (m23gen SPLIT env); per-module CPU and wall are summed into result.tsv.
# Env: TREE (required), DATA (data/s7r), LAYOUT (split), UIDS (2,5,7,8,9), CLROOT (pid:cidx, default: first interval of the cluster in $DATA/clusters.tsv).
set -eo pipefail
CL="$1"; SEGS="$2"; WORKERS="${3:-3}"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
DATA="${DATA:-data/s7r}"; LAYOUT="${LAYOUT:-split}"; UIDS="${UIDS:-2,5,7,8,9}"; : "${TREE:?TREE not set}"
PAR="$(cat $DATA/lane_par.txt)"
O="out/m23/$CL"; mkdir -p "$O/q" out/logs
WC="$ROOT/rust/wconv/target/release/wconv"; GEN="$ROOT/rust/m23gen/target/release/m23gen"
RP=$(awk -F'\t' -v c="$CL" '$1==c{print $2}' $DATA/clusters.tsv); RC=$(awk -F'\t' -v c="$CL" '$1==c{print $3}' $DATA/clusters.tsv)
[ -n "$RP" ] || { echo "unknown cluster $CL"; exit 1; }
[ -n "${CLROOT:-}" ] && { RP="${CLROOT%%:*}"; RC="${CLROOT##*:}"; }
HDRMOD=LRSpectrumFull.Delta5.N7.M1.S7.HdrS7
# 1. the header module (hand-written, one lean call)
if [ ! -e ".lake/build/lib/lean/$(echo $HDRMOD | tr . /).olean" ]; then echo "$HDRMOD" > out/hdr.list; scripts/ci/build.sh out/hdr.list s7-hdr; fi
IFS=';' read -ra SS <<< "$SEGS"
GA=(); k=0; T0C=$(date +%s); NODES=0
for seg in "${SS[@]}"; do
  IFS=: read -r pid from to nch dig <<< "$seg"
  q="$O/q/$k"; mkdir -p "$q"
  echo "== segment $k piece $pid chunks [$from,$to) of $nch"
  pp="$pid"; [ "$pid" = 0000000000000000 ] && pp=seed
  "$WC" "$TREE" "$q" "pieces=$pp" budget=300 "from=$from" "to=$to" idmap=1 "par=$PAR" > "$O/conv-$k.log" 2>&1 || { tail -5 "$O/conv-$k.log"; echo "CONVERTER FAILED (lane overflow or error)"; exit 1; }
  grep -E '^pieces |^LIDS' "$O/conv-$k.log"; grep -q ' errors 0 ' "$O/conv-$k.log" || { echo "CONVERTER ERRORS"; head -20 "$O/conv-$k.log"; exit 1; }
  pl="$(grep -E "^PIECE $pid " "$O/conv-$k.log")"; oc="$(echo "$pl" | awk '{print $6}')"; od="$(echo "$pl" | awk '{print $10}')"
  [ "$oc" = "$nch" ] && [ "$od" = "$dig" ] || { echo "PLAN MISMATCH piece $pid: chunks $oc vs $nch, digest $od vs $dig"; exit 1; }
  nf=$(ls "$q" | grep -c '\.qchunk$'); [ "$nf" = $(( to - from )) ] || { echo "EMITTED $nf chunk files, expected $(( to - from ))"; exit 1; }
  NODES=$(( NODES + $(echo "$pl" | awk '{print $8}') ))
  GA+=(--seg "$pid:$from:$to:$q"); k=$((k+1))
done
CONV=$(( $(date +%s) - T0C )); echo "conversion wall $CONV s"
T1=$(date +%s)
SPLIT=$([ "$LAYOUT" = split ] && echo 1 || echo 0) "$GEN" --out "$ROOT" --par "$PAR" --cover $DATA/cover.tsv --roots $DATA/roots.tsv --cluster-root "$RP:$RC" "${GA[@]}" --tag "$CL" \
  --hdr hdrS7 --hdrok hdrOK_S7 --hdrmod $HDRMOD --u "$UIDS" | tee "$O/gen.log"
grep -q '^M23GEN OK' "$O/gen.log" || { echo "GENERATOR FAILED"; exit 1; }
GENS=$(( $(date +%s) - T1 ))
if grep -rEl 'sorry|native_decide|skipKernelTC|ofReduceBool|^axiom |implemented_by|unsafe' LRSpectrumFull/Delta5/N7/M1/Gen/P* LRSpectrumFull/Delta5/N7/M1/Gen/Ext.lean LRSpectrumFull/Delta5/N7/M1/Gen/Lane.lean LRSpectrumFull/Delta5/N7/M1/Gen/JobCover_$CL.lean LRSpectrumFull/Delta5/N7/M1/Gen/Cluster_$CL.lean LRSpectrumFull/Delta5/N7/M1/Gen/T0All.lean 2>/dev/null; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
# declaration names of the generated source (layout independence check): sorted, hashed
grep -rhoE '^(theorem|noncomputable def|def|abbrev) [A-Za-z0-9_.]+' LRSpectrumFull/Delta5/N7/M1/Gen/P* LRSpectrumFull/Delta5/N7/M1/Gen/T0All.lean 2>/dev/null | awk '{print $NF}' | sort > "$O/names.txt" || true
{ echo LRSpectrumFull.Delta5.N7.M1.Gen.Lane; echo LRSpectrumFull.Delta5.N7.M1.Gen.Ext; cat modules.list; echo "LRSpectrumFull.Delta5.N7.M1.Gen.JobCover_$CL"; echo "LRSpectrumFull.Delta5.N7.M1.Gen.Cluster_$CL"; } > "$O/modules.list"
cp manifest.tsv "$O/manifest.tsv"; cp external_imports.tsv "$O/external_imports.tsv"; cp "stmt-$CL.tsv" "$O/stmt-$CL.tsv"; rm -f modules.list manifest.tsv external_imports.tsv "stmt-$CL.tsv"
echo "layout $LAYOUT modules: $(wc -l < "$O/modules.list"), generated source: $(du -sm LRSpectrumFull/Delta5/N7/M1/Gen | cut -f1) MB"
rm -f out/time-*.txt
T2=$(date +%s)
python3 -I scripts/ci/par_build.py "$O/modules.list" "s7r-$CL" "$WORKERS" 2>&1 | tee "$O/build.log" | grep -E 'BUILD|FAIL|DEADLOCK|GATE|^ok .*(Cluster|JobCover|Lane|Ext)' || true
LEANS=$(( $(date +%s) - T2 ))
grep -q "BUILD PASS" "$O/build.log" || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
cp out/ledger-s7r-$CL.tsv "$O/ledger-modules.tsv"; mkdir -p "$O/times"; cp out/time-*.txt "$O/times/" 2>/dev/null || true
grep -h "cluster_$CL' depends on axioms" out/logs/*Cluster_$CL.log | tee "$O/axioms.txt"
grep -h "jobcover_$CL' depends on axioms" out/logs/*JobCover_$CL.log | tee -a "$O/axioms.txt" || true
[ "$(grep -c 'depends on axioms' "$O/axioms.txt")" -ge 1 ] || { echo "axiom line missing"; exit 1; }
grep -q "propext" "$O/axioms.txt" && ! grep -Eq "sorryAx|ofReduceBool|Lean.trustCompiler" "$O/axioms.txt" || { echo "AXIOM CHECK FAILED"; exit 1; }
# timing summary: kernel-check CPU (modules ending in R in split layout, all P* modules in classic), assembly CPU, busy lanes
python3 -I - "$O" "$LAYOUT" "$CL" "$NODES" "$CONV" "$GENS" "$LEANS" "$WORKERS" <<'PY' | tee "$O/result.tsv"
import sys, glob, os, re, hashlib
O, lay, cl, nodes, conv, gens, leans, w = sys.argv[1:9]
cpu = {}; wall = {}; rss = 0
for f in glob.glob(O + '/times/time-*.txt'):
    m = os.path.basename(f)[5:-4]; t = open(f).read()
    u = float(re.search(r'User time \(seconds\): ([\d.]+)', t).group(1)); s = float(re.search(r'System time \(seconds\): ([\d.]+)', t).group(1))
    e = re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([\d:.]+)', t).group(1); p = [float(x) for x in e.split(':')]
    wl = p[-1] + 60 * p[-2] + (3600 * p[-3] if len(p) == 3 else 0)
    cpu[m] = u + s; wall[m] = wl; rss = max(rss, int(re.search(r'Maximum resident set size \(kbytes\): (\d+)', t).group(1)))
gen = {m: v for m, v in cpu.items() if '.Gen.P' in m}
ck = {m: v for m, v in gen.items() if m.endswith('R')} if lay == 'split' else gen
asm = {m: v for m, v in gen.items() if m not in ck}
nodes = int(nodes); tot_cpu = sum(cpu.values()); tot_wall = sum(wall.values()); leans = float(leans)
names = hashlib.sha256(open(O + '/names.txt', 'rb').read()).hexdigest()[:16]
st = [l.split('\t') for l in open(glob.glob(O + '/stmt-*.tsv')[0])][0]; stsha = hashlib.sha256(st[6].encode()).hexdigest()[:16]
hdr = 'layout\tcluster\tnodes\tmodules\tconv_s\tgen_s\tlean_wall_s\tworkers\tsum_wall_s\tsum_cpu_s\tck_cpu_s\tasm_cpu_s\tbusy_lanes\tms_node_wall\tms_node_cpu\tms_node_ck_cpu\tmax_rss_mb\tnames_sha16\tstmt_t0_sha16'
print(hdr)
print('\t'.join(str(x) for x in [lay, cl, nodes, len(cpu), conv, gens, '%.0f' % leans, w, '%.0f' % tot_wall, '%.0f' % tot_cpu, '%.0f' % sum(ck.values()), '%.0f' % sum(asm.values()), '%.2f' % (tot_wall / leans), '%.1f' % (1000 * leans / nodes), '%.1f' % (1000 * tot_cpu / nodes), '%.1f' % (1000 * sum(ck.values()) / nodes), rss // 1024, names, hashlib.sha256((st[4] + st[2] + st[3]).encode()).hexdigest()[:16]]))
PY
sha=$(sha256sum "LRSpectrumFull/Delta5/N7/M1/Gen/Cluster_$CL.lean" | cut -d' ' -f1); st=$(cut -f7 "$O/stmt-$CL.tsv" | sha256sum | cut -c1-16)
printf 'cluster\tlayout\tmodules\tstmt_sha16\tcluster_src_sha\taxioms\tstatus\n%s\t%s\t%s\t%s\t%s\t%s\tPASS\n' "$CL" "$LAYOUT" "$(wc -l < "$O/modules.list")" "$st" "$sha" "$(head -1 "$O/axioms.txt" | sed 's/.*: //')" > "$O/ledger.tsv"
echo "S7R CLUSTER $CL PASS ($LAYOUT)"
