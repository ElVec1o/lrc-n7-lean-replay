#!/bin/bash
# SPDX-License-Identifier: CC-BY-4.0
# eci_memguard.sh CEIL_MB LOGFILE PATTERN [STOPFILE] : every 2 s sum the RSS of all processes whose command line matches PATTERN (pgrep -f), keep the peak in LOGFILE.peak,
# write one line per 60 s to LOGFILE; above CEIL_MB: touch STOPFILE (graceful stop between items), and after 20 s more SIGKILL the matching processes (line MEMKILL in LOGFILE).
# Ends when no process matches for 10 consecutive checks after it has seen one.  Works on Linux and macOS (ps -o rss= is in kB on both).
CEIL="$1"; LOG="$2"; PAT="$3"; STOP="${4:-}"; peak=0; seen=0; gone=0; last=0; over=0
while true; do
  P=$(pgrep -f "$PAT" | grep -v "^$$\$" | tr '\n' ',' | sed 's/,$//')
  if [ -z "$P" ]; then gone=$((gone+1)); [ "$seen" = 1 ] && [ "$gone" -ge 10 ] && break; [ "$seen" = 0 ] && [ "$gone" -ge 300 ] && break; sleep 2; continue; fi
  seen=1; gone=0
  KB=$(ps -o rss= -p "$P" 2>/dev/null | awk '{s+=$1} END{print s+0}'); MB=$((KB/1024))
  [ "$MB" -gt "$peak" ] && { peak=$MB; echo "$peak" > "$LOG.peak"; }
  now=$(date +%s); if [ $((now-last)) -ge 60 ]; then echo "$(date -u +%T) rss_mb=$MB peak_mb=$peak" >> "$LOG"; last=$now; fi
  if [ "$MB" -gt "$CEIL" ]; then
    over=$((over+1))
    if [ "$over" = 1 ]; then echo "$(date -u +%T) OVER ceiling: rss=$MB > $CEIL (stop file touched)" >> "$LOG"; [ -n "$STOP" ] && touch "$STOP"; fi
    if [ "$over" -ge "${OVERN:-10}" ]; then echo "$(date -u +%T) MEMKILL rss=$MB > $CEIL" >> "$LOG"; kill -9 $(echo "$P" | tr ',' ' ') 2>/dev/null; fi
  else over=0; fi
  sleep 2
done
echo "$(date -u +%T) guard end peak_mb=$peak" >> "$LOG"
