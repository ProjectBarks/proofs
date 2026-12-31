#!/bin/bash
# Installs the pinned Lean toolchain and libraries under ${LEAN_HOME:-/tmp/leanprobe}. Safe to rerun on a restored cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pin() { python3 -c "import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])" "$here/toolchain.json" "$1"; }
B=${LEAN_HOME:-/tmp/leanprobe}
LEAN=$(pin lean) REPO=$(pin repo) PIN=$(pin commit)
mkdir -p "$B"; cd "$B"
export ELAN_HOME=$B/elan PATH=$B/elan/bin:$PATH
if [ ! -x "$ELAN_HOME/bin/elan" ]; then
  curl -sSfL --retry 4 -o elan.tgz "https://github.com/leanprover/elan/releases/download/$(pin elan)/elan-$(uname -m)-unknown-linux-gnu.tar.gz"
  if [ "$(uname -m)" = x86_64 ]; then echo "$(pin elan_sha256)  elan.tgz" | sha256sum -c; fi
  tar xzf elan.tgz elan-init
  ./elan-init -y --no-modify-path --default-toolchain "$LEAN"
  rm -f elan.tgz elan-init
fi
elan toolchain install "$LEAN"
if [ "$(git -C fc rev-parse HEAD 2>/dev/null || true)" != "$PIN" ]; then
  git init -q fc
  git -C fc remote remove origin 2>/dev/null || true
  git -C fc remote add origin "https://github.com/$REPO"
  git -C fc fetch -q --depth 1 origin "$PIN"
  git -C fc checkout -q -f FETCH_HEAD
  rm -f "fc/.cache_ok"
fi
cd fc
if [ ! -f .cache_ok ]; then lake exe cache get; touch .cache_ok; fi
lake build FormalConjecturesUtil >/dev/null
echo "Lean workspace ready in $B/fc"
