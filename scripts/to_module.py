#!/usr/bin/env python3
"""Mechanical module conversion: prepend `module`, make every import `public import`,
and open `@[expose] public section` after the import block. Usage: to_module.py SRC DST"""
import sys, re
src, dst = sys.argv[1], sys.argv[2]
lines = open(src, encoding='utf-8').read().split('\n')
out = ['module', '']
i = 0
imps = []
while i < len(lines) and (lines[i].startswith('import ') or lines[i].strip() == ''):
    if lines[i].startswith('import '):
        imps.append('public ' + lines[i])
    i += 1
out += imps + ['', '@[expose] public section', ''] + lines[i:]
open(dst, 'w', encoding='utf-8').write('\n'.join(out))
