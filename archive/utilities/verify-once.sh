#!/usr/bin/env bash
set -uo pipefail
cd /root/unit-distance || exit 2
current=reports/final
printf 'Start %s UTC\n' "$(date -u '+%F %T')" > "$current/verify-times.txt"
bash utilities/verify.sh final > "$current/full.log" 2>&1
status=$?
printf 'End %s UTC\nExit status %d\n' "$(date -u '+%F %T')" "$status" >> "$current/verify-times.txt"
exit "$status"
