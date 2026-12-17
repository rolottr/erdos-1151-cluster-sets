"""Numerical checks of Chojecki's proof of Erdős #1151. Our contribution is verification."""
from decimal import Decimal as D, getcontext
from math import cos, sin, pi, log, fsum

getcontext().prec = 70
angles = {"golden ratio - 1": (D(5).sqrt()-1)/2, "sqrt(2) - 1": D(2).sqrt()-1,
          "Liouville": sum(D(10)**-k for k in [1, 2, 6, 24])}
# The omitted factorials start at 120, below the precision of this experiment.
for name, alpha in angles.items():
    count = 0
    maxima = [0., 0., 0.]
    for n in range(2, 5001):
        phase = n*alpha
        k = int(phase)
        delta = float(phase-k-D("0.5"))
        if abs(n*delta) > 2:
            continue
        theta = pi*float(alpha)
        amplitude = abs(sin(pi*delta))
        def weight(i):
            phi = pi*(i+0.5)/n
            gap = pi*((k-i)+delta)/n
            return amplitude*sin(phi)/(2*n*sin((phi+theta)/2)*abs(sin(gap/2)))
        near = weight(k)
        tail = fsum(weight(i) for i in range(n) if i != k)
        ratios = [near, tail/(4*amplitude*(1+log(n))), near+tail]
        assert ratios[0] <= pi+1e-10 and ratios[1] <= 1+1e-10
        maxima = list(map(max, maxima, ratios))
        count += 1
    print(name, count, *(round(x, 8) for x in maxima))
