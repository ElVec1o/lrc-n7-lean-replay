#!/usr/bin/env python3
"""tree digest as in n7check9 `treehash`: sha256 of the manifest text, one line `relpath TAB size TAB sha256(file) LF` per regular file, sorted bytewise.
usage: l26_treehash.py DIR [expected]   (exit 1 on mismatch)"""
import sys, os, hashlib
d = sys.argv[1]; lines = []
for root, dirs, files in os.walk(d):
    for f in files:
        p = os.path.join(root, f); assert not os.path.islink(p), p
        rel = os.path.relpath(p, d).replace(os.sep, '/')
        b = open(p, 'rb').read()
        lines.append(f'{rel}\t{len(b)}\t{hashlib.sha256(b).hexdigest()}\n'.encode())
lines.sort()
h = hashlib.sha256(b''.join(lines)).hexdigest()
print(h)
if len(sys.argv) > 2 and sys.argv[2] != h:
    print('TREEHASH MISMATCH, expected', sys.argv[2]); sys.exit(1)
