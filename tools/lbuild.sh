#!/usr/bin/env bash
# Limit concurrent `lake build`s across agents to SLOTS (more exhausts commit memory here).
# Usage: bash tools/lbuild.sh <targets...>
SLOTS=2
DIR="$(dirname "$0")/../.lake"
got=""
while [ -z "$got" ]; do
  for i in $(seq 1 $SLOTS); do
    L="$DIR/build.lock.$i"
    if mkdir "$L" 2>/dev/null; then echo $$ > "$L/pid"; got="$L"; break; fi
    owner=$(cat "$L/pid" 2>/dev/null)
    # free the slot if its owner died, or after 40 min
    if { [ -n "$owner" ] && ! kill -0 "$owner" 2>/dev/null; } || [ -n "$(find "$L" -maxdepth 0 -mmin +40 2>/dev/null)" ]; then
      rm -rf "$L"
    fi
  done
  [ -z "$got" ] && sleep 5
done
trap 'rm -rf "$got"' EXIT
lake build "$@"
