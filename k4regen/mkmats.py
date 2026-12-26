# mkmats.py DATADIR : writes DATADIR/mats.txt, one line per piece: "<id> <row of 128 numbers>" (streaming, text glue)
import sys, os
d = sys.argv[1]
out = open(os.path.join(d, 'mats.txt'), 'w')
for line in open(os.path.join(d, 'manifest.txt')):
    f = line.split()
    with open(os.path.join(d, f[1])) as fh:
        while True:
            l0 = fh.readline()
            if not l0: break
            l1 = fh.readline(); fh.readline(); fh.readline()
            out.write(l0.split()[0] + ' ' + l1)
out.close()
