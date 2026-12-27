# LRC CI cap (2026-12-28)

The Free plan runs at most 20 hosted jobs at once across ALL repos of the account.  Our budget is CAP = 18 (>= 2 slots stay free for other work).

Per-matrix `max-parallel` (a matrix never occupies more than this many slots of its run; plan/tools/base/summary jobs add 1-3):
| workflow | max-parallel |
|---|---|
| replay-k5 (3 stages, run in sequence), replay-l26 | input `maxpar`, default 6 |
| replay-p3, replay-st5, replay-st5-split, p3-engine, replay-k6-p1, s7-cert, build-targets, replay-data, n7-k4-regen | 6 |
| clean-rebuild | 1 |

Rule: at most THREE matrix runs of ours at once (3 x 6 = 18) and never dispatch another while `scripts/ci/ci_cap.py N` (counts in-progress + refill-limited queued jobs of our four repos) exits non-zero.
A matrix started with a larger `maxpar` than 6 must be agreed with the lead (the k5 run 52123992506 used 10).
Per-workflow `concurrency:` groups were NOT used: GitHub keeps only one pending run per group and silently cancels the older pending ones.
Not changed here: workflows of lrc-s7-lean-replay, lrc-s6-worst-time-lean, lonely-runner-status-ledger (other repos; report to the lead).
