#!/bin/bash
# m23_job.sh CLUSTER SEGS [WORKERS] : one matrix job of the cluster replay of St(6; L26) (GEN_M23 generator, CI integration 2026-12-27).
# CLUSTER = k### (data/l26/plan.tsv); SEGS = "pid:from:to:chunks:digest;..." = the intervals of the cluster.  The cluster root is the chunk of the cluster's first interval of clusters.tsv.
# Steps: unpack + hash-check the tree; per segment: wconv (global lane parameters, idmap), digest/chunk-count check against the plan; m23gen (--cover = whole forest,
# --roots = T0 literals of all cluster roots, --cluster-root) writes the chunk modules, Ext (external child roots as hypotheses ExtAll), JobCover and Cluster_<k>;
# forbidden-construct grep; parallel build; axiom check of cluster_<k>.  The kernel proves  Stmt_<k> : CascOKOn -> ExtAll -> Good (root).  The glue of the clusters is
# the separate assembly (m23gen --assemble): the final result is CONDITIONAL on the CI-verified cluster statements.
set -eo pipefail
CL="$1"; SEGS="$2"; WORKERS="${3:-3}"; PAR="$(cat data/l26/lane_par.txt)"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
O="out/m23/$CL"; mkdir -p "$O/q" out/m23/tree out/logs
tar xJf data/l26/St6_2to6x0.tar.xz -C out/m23/tree
python3 -I scripts/ci/l26_treehash.py out/m23/tree/St6_2to6x0 "$(cat data/l26/treehash.txt)"
TREE="$ROOT/out/m23/tree/St6_2to6x0"; WC="$ROOT/rust/wconv/target/release/wconv"; GEN="$ROOT/rust/m23gen/target/release/m23gen"
RP=$(awk -F'\t' -v c="$CL" '$1==c{print $2}' data/l26/clusters.tsv); RC=$(awk -F'\t' -v c="$CL" '$1==c{print $3}' data/l26/clusters.tsv)
[ -n "$RP" ] || { echo "unknown cluster $CL"; exit 1; }
IFS=';' read -ra SS <<< "$SEGS"
GA=(); k=0; T0C=$(date +%s)
for seg in "${SS[@]}"; do
  IFS=: read -r pid from to nch dig <<< "$seg"
  q="$O/q/$k"; mkdir -p "$q"
  echo "== segment $k piece $pid chunks [$from,$to) of $nch"
  pp="$pid"; [ "$pid" = 0000000000000000 ] && pp=seed
  "$WC" "$TREE" "$q" "pieces=$pp" budget=300 "from=$from" "to=$to" idmap=1 "par=$PAR" > "$O/conv-$k.log" 2>&1 || { tail -5 "$O/conv-$k.log"; echo "CONVERTER FAILED (lane overflow or error)"; exit 1; }
  grep -E '^pieces ' "$O/conv-$k.log"; grep -q ' errors 0 ' "$O/conv-$k.log" || { echo "CONVERTER ERRORS"; head -20 "$O/conv-$k.log"; exit 1; }
  pl="$(grep -E "^PIECE $pid " "$O/conv-$k.log")"; oc="$(echo "$pl" | awk '{print $6}')"; od="$(echo "$pl" | awk '{print $10}')"
  [ "$oc" = "$nch" ] && [ "$od" = "$dig" ] || { echo "PLAN MISMATCH piece $pid: chunks $oc vs $nch, digest $od vs $dig"; exit 1; }
  nf=$(ls "$q" | grep -c '\.qchunk$'); [ "$nf" = $(( to - from )) ] || { echo "EMITTED $nf chunk files, expected $(( to - from ))"; exit 1; }
  GA+=(--seg "$pid:$from:$to:$q"); k=$((k+1))
done
echo "conversion wall $(( $(date +%s) - T0C )) s"
"$GEN" --out "$ROOT" --par "$PAR" --cover data/l26/cover.tsv --roots data/l26/roots.tsv --cluster-root "$RP:$RC" "${GA[@]}" --tag "$CL" | tee "$O/gen.log"
grep -q '^M23GEN OK' "$O/gen.log" || { echo "GENERATOR FAILED"; exit 1; }
if grep -rEl 'sorry|native_decide|skipKernelTC|ofReduceBool|^axiom |implemented_by|unsafe' LRSpectrumFull/Delta5/N7/M1/Gen/P* LRSpectrumFull/Delta5/N7/M1/Gen/Ext.lean LRSpectrumFull/Delta5/N7/M1/Gen/Lane.lean LRSpectrumFull/Delta5/N7/M1/Gen/JobCover_$CL.lean LRSpectrumFull/Delta5/N7/M1/Gen/Cluster_$CL.lean; then echo "FORBIDDEN CONSTRUCT in generated source"; exit 1; fi
{ echo LRSpectrumFull.Delta5.N7.M1.Gen.Lane; echo LRSpectrumFull.Delta5.N7.M1.Gen.Ext; cat modules.list; echo "LRSpectrumFull.Delta5.N7.M1.Gen.JobCover_$CL"; echo "LRSpectrumFull.Delta5.N7.M1.Gen.Cluster_$CL"; } > "$O/modules.list"
cp manifest.tsv "$O/manifest.tsv"; cp external_imports.tsv "$O/external_imports.tsv"; cp "stmt-$CL.tsv" "$O/stmt-$CL.tsv"; rm -f modules.list manifest.tsv external_imports.tsv "stmt-$CL.tsv"
echo "modules: $(wc -l < "$O/modules.list"), generated source: $(du -sm LRSpectrumFull/Delta5/N7/M1/Gen | cut -f1) MB"
python3 -I scripts/ci/par_build.py "$O/modules.list" "m23-$CL" "$WORKERS" 2>&1 | tee "$O/build.log" | grep -E 'BUILD|FAIL|DEADLOCK|GATE|^ok .*(Cluster|JobCover|Lane|Ext)' || true
grep -q "BUILD PASS" "$O/build.log" || { tail -40 "$O/build.log"; echo "BUILD FAILED"; exit 1; }
cp out/ledger-m23-$CL.tsv "$O/ledger-modules.tsv"
grep -h "cluster_$CL' depends on axioms" out/logs/*Cluster_$CL.log | tee "$O/axioms.txt"
grep -h "jobcover_$CL' depends on axioms" out/logs/*JobCover_$CL.log | tee -a "$O/axioms.txt"
n=$(wc -l < "$O/axioms.txt"); [ "$n" = 2 ] || { echo "axiom lines missing (cached modules have no log; delete the cache entry): $n"; exit 1; }
grep -q "propext" "$O/axioms.txt" && ! grep -Eq "sorryAx|ofReduceBool|Lean.trustCompiler" "$O/axioms.txt" || { echo "AXIOM CHECK FAILED"; exit 1; }
sha=$(sha256sum "LRSpectrumFull/Delta5/N7/M1/Gen/Cluster_$CL.lean" | cut -d' ' -f1); st=$(cut -f7 "$O/stmt-$CL.tsv" | sha256sum | cut -c1-16)
printf 'cluster\tchunks\tmodules\tstmt_sha16\tcluster_src_sha\taxioms\tstatus\n%s\t%s\t%s\t%s\t%s\t%s\tPASS\n' "$CL" "$(awk -F'\t' -v c="$CL" '$1==c{print $2}' data/l26/plan.tsv)" "$(wc -l < "$O/modules.list")" "$st" "$sha" "$(head -1 "$O/axioms.txt" | sed 's/.*: //')" > "$O/ledger.tsv"
echo "M23 CLUSTER $CL PASS"
