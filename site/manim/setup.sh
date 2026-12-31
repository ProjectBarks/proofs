#!/usr/bin/env bash
# One-time setup for recording animations. Building the page does not need it.
set -euo pipefail
if ! command -v latex >/dev/null || ! command -v dvisvgm >/dev/null; then
  if command -v apt-get >/dev/null; then
    sudo apt-get update
    sudo apt-get install -y texlive-latex-recommended texlive-latex-extra dvisvgm pkg-config libcairo2-dev libpango1.0-dev python3-dev python3-venv xvfb
  else
    echo "Install LaTeX with dvisvgm, cairo and pango first." >&2
    exit 1
  fi
fi
python3 -m venv "$HOME/.manimgl"
"$HOME/.manimgl/bin/pip" install 'manimgl==1.7.2' 'setuptools<81'
