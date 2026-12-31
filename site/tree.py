"""The layout of this repository: proofs/<field>/<id>/, with metadata and tooling in site/."""
import hashlib, json, os, re

META = "site/proofs.json"  # {id: metadata}
GROUPS = "site/collections"  # <id>.md, entries that combine several proofs

