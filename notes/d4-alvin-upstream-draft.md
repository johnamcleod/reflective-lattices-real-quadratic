# Upstream report for rgugliel/AlVin

**Sent 2026-12-01** (user approval) as issue #15 and PR #16, rewritten in ASD-STE100 with re-run numbers; the posted text is the reference. The first draft follows.

**Title:** Lower bound for the first coordinate rounds the wrong way for negative values (missed roots over quadratic fields)

In `quadraticinteger_alvinfractions.cpp` (`QuadraticInteger_VFs::computeNextAlVinFractions`, both the
`isOneMod4` branch and the other one), the lower bound of the rational part `x` of the first coordinate
is computed as

```cpp
iXMin = (iTemp % 2) ? iTemp / 2 + 1 : iTemp / 2; // ceil
```

C++ integer division truncates towards zero, so for odd negative `iTemp` this is ceil + 1
(e.g. `iTemp = -3` gives `0` instead of `-1`), and candidates with `x = ceil(iTemp/2)` are skipped.

Examples (commit d92006a):
- `-k="Q[sqrt 13]" -qf "-T,1,1"`: AlVin ends with 5 vectors (a pentagon of area 5π/4); the root
  `(-1 + T, T, 0)` of norm 6 - 2T is missed, and the chamber is a quadrilateral (area 5π/12).
- `-k="Q[sqrt 13]" -qf "-T,1,1,1"`: 15 vectors instead of 10.
- `-k="Q[sqrt 2]" -qf "-11-8T,1,1,1"`: 17 vectors instead of 6; `-qf "-7-5T,1,1,1"`: the root
  `(-1 + T, 1 + T, 0, 0)` is missed.

In each case the vectors found are genuine roots, so the reflectivity conclusion is right, but the polytope
belongs to a reflection subgroup of finite index, not to the full reflection group.

Fix: `iXMin = (iTemp >= 0) ? (iTemp + 1) / 2 : -((-iTemp) / 2);` With it, the four examples give the
chambers above, and on 133 further diagonal forms over Q(sqrt 2), Q(sqrt 3), Q(sqrt 5), Q(sqrt 13) the
output is unchanged.
