"""D4 experiment 2 (2026-12-01): the search ideas of our diagonal fast path (zphi/vinbergdiag.py)
in AlVin's QuadraticInteger_AlVin::findVector (quadraticinteger_alvin.cpp). Applied on top of
fix_alvin_x0.py and alvin_static_cast.py.

Every exact test of the original loop body is kept; the changes only narrow the loop ranges
(floating-point bounds with a margin of 2, re-checked exactly where the bound is not already
implied by an exact test):
  (1) last coordinate: x_n^2 = S / q_n determines x_n up to the sign of its conjugate, so the
      loops visit only the (first, second) pairs within 2 of the two solutions;
  (2) sorted coordinates: if x_i >= x_{i+1} >= ... >= x_n >= 0 with equal positive
      coefficients q (iComponentLessThan chain to the end), then k q x_i^2 >= S at the identity
      embedding, k = n - i + 1; values below are skipped (exact test kept as well);
  (3) x_i >= 0 at the identity embedding (already required by the original body) bounds the
      inner loop from below instead of being tested after the arithmetic.
Values skipped by (1) and (2) may pass the original pre-admissibility tests; they then would have
entered the admissibility block, whose early stop (bReturn) assumes monotonicity. The output is
nevertheless unchanged: proof in notes/d4-alvin-profile.md ("Proof that AlVin-search gives the same
output"). Confirmed on the 145-step acceptance (tools/d4_alvin_fix.py with this binary).

Usage: python3 alvin_search.py <AlVin source dir>"""
import pathlib
import sys

f = pathlib.Path(sys.argv[1]) / "quadraticinteger_alvin.cpp"
t = f.read_text()


def rep(old, new):
    global t
    assert t.count(old) == 1, ("unexpected source", old[:60])
    t = t.replace(old, new)


rep('#include "quadraticinteger_alvin.h"\n', '#include "quadraticinteger_alvin.h"\n#include <algorithm>\n#include <cmath>\n')

rep('''  qiConjSumComp.conjugate();
''', '''  qiConjSumComp.conjugate();

  // ---- D4 search bounds (see tools/patches/alvin_search.py) ----
  const double dSqrtD(std::sqrt((double)QuadraticInteger::d));
  const double dOmegaId(isOneMod4 ? (1.0 + dSqrtD) / 2.0 : dSqrtD);
  const double dOmegaSi(isOneMod4 ? (1.0 - dSqrtD) / 2.0 : -dSqrtD);
  auto idVal = [&](const QuadraticInteger &q) {
    return (double)q.a + (double)q.b * dOmegaId;
  };
  auto siVal = [&](const QuadraticInteger &q) {
    return (double)q.a + (double)q.b * dOmegaSi;
  };
  // (2) chain of sorted coordinates with equal coefficients up to the end
  unsigned int iChain(1), jChain(iIndex + 1);
  while (jChain <= iDimension && iComponentLessThan[jChain] == jChain - 1 &&
         qiQF[jChain].isEqualTo(qiQF[iIndex])) {
    iChain++;
    jChain++;
  }
  const bool bChainToEnd(jChain == iDimension + 1 &&
                         qiQF[iIndex].isGreaterThan(0) && iChain >= 2);
  QuadraticInteger qiChainK(qiQF[iIndex]);
  qiChainK.multiplyBy((int)iChain);
  double dLowId(0.0); // (3) x_i >= 0
  if (bChainToEnd)
    dLowId = std::max(dLowId,
                      std::sqrt(std::max(0.0, idVal(qiSumComp) / idVal(qiChainK))));
  // (1) last coordinate: x^2 = S / q in both embeddings
  const bool bLast(iIndex == iDimension);
  double dLastId(0.0), dLastSi(0.0);
  long int iLastF1(0), iLastF2(0);
  if (bLast) {
    dLastId = std::sqrt(std::max(0.0, idVal(qiSumComp) / idVal(qiQF[iIndex])));
    dLastSi = std::sqrt(std::max(0.0, siVal(qiSumComp) / siVal(qiQF[iIndex])));
    for (int s(0); s < 2; s++) {
      double xs(s ? -dLastSi : dLastSi);
      double bb((dLastId - xs) / (dOmegaId - dOmegaSi)), aa(dLastId - bb * dOmegaId);
      long int f(std::lround(isOneMod4 ? bb : aa));
      (s ? iLastF2 : iLastF1) = f;
    }
  }
  const double dSecCoeff(isOneMod4 ? 1.0 : dOmegaId); // id value = cF + iSec * dSecCoeff
''')

rep('''  for (long int iFirst(iFirstMin); iFirst <= iFirstMax && !bReturn; iFirst++) {
''', '''  for (long int iFirst(iFirstMin); iFirst <= iFirstMax && !bReturn; iFirst++) {
    if (bLast && std::labs(iFirst - iLastF1) > 2 && std::labs(iFirst - iLastF2) > 2)
      continue; // (1)
''')

rep('''    for (iSec = iSecMin; iSec <= iSecMax; iSec++) {
''', '''    {
      const double cF(isOneMod4 ? (double)iFirst * dOmegaId : (double)iFirst);
      long int iLo((long int)std::floor((dLowId - cF) / dSecCoeff) - 2); // (2), (3)
      if (bLast) {
        iLo = std::max(iLo, (long int)std::floor((dLastId - cF) / dSecCoeff) - 2); // (1)
        iSecMax = std::min(iSecMax, (long int)std::ceil((dLastId - cF) / dSecCoeff) + 2);
      }
      iSecMin = std::max(iSecMin, iLo);
    }
    for (iSec = iSecMin; iSec <= iSecMax; iSec++) {
''')

rep('''      if (!qi.isGreaterOEThan(0))
        continue;
''', '''      if (!qi.isGreaterOEThan(0))
        continue;

      if (bChainToEnd) { // (2), exact: k q x_i^2 >= S
        qiTemp.set(&qi);
        qiTemp.multiplyBy(&qi);
        qiTemp.multiplyBy(&qiChainK);
        if (qiTemp.isLessThan(qiSumComp))
          continue;
      }
''')

f.write_text(t)
print("patched", f)
