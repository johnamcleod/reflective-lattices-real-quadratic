\\ Independent certificate checker (referee report 2, M1(c) and M3).
\\
\\ Written in PARI/GP from the statements of Paper 1 (Propositions 7.2, 7.3, 7.5, Lemmas 7.1,
\\ 7.4 and 4.4), separately from the Python search and checking code (zphi/): it shares no
\\ code with it and reads only the certificates (tools/indep/export.py). All decisions are
\\ exact: elements of K = Q(sqrt(disc)) are PARI quadratic numbers (t_QUAD), signs at the
\\ identity embedding are decided by integer comparisons, and the enumeration of nearby
\\ mirrors is an exact Fincke-Pohst enumeration over the rationals written below (PARI's
\\ qfminim is not used, since its documentation gives no guarantee against roundoff).
\\ Floating point is used only to choose subdivision points and LLL bases, which affects
\\ running time, not correctness.
\\
\\ Usage: gp -q tools/indep/check.gp  with  D = 2 | 3 | 5 | 13  set first, e.g.
\\   echo 'D=5; read("tools/indep/check.gp"); main()' | gp -q -s 2G
\\ Output: data/indep/result_D.txt, one line per record, and a final summary line.

default(realprecision, 300);
default(nbthreads, 1);   \\ the multithreaded CRT in ZM_inv deadlocked twice (main thread in pthread_join)

\\ ------------------------------------------------------------------ the ring
setring(D) = {
  DISC = if(D == 2, 8, if(D == 3, 12, D));            \\ quadgen(8): w = sqrt2; quadgen(5), quadgen(13): (1+sqrt)/2
  w = quadgen(DISC);
  C1 = if(DISC % 4 == 1, 1, 0);       \\ w = (C1 + sqrt(DISC))/2
  NFPOL = if(D == 2, x^2 - 2, if(D == 3, x^2 - 3, if(D == 5, x^2 - x - 1, x^2 - x - 3)));
  BNF = bnfinit(NFPOL, 1);
  if(BNF.no != 1, error("class number"));
  EPS = q_of(BNF.fu[1]);
  NEG = (norm(EPS) == -1);   \\ (Neg) of Paper 1; false over Z[sqrt3] (Paper 2)
  if(!NEG, if(!tpos(EPS), EPS = -EPS); if(!tpos(EPS), error("EPS")));
  GMAX = 60;
  GPOL = vector(GMAX, m, if(m >= 2, polresultant(polcyclo(m, 'z), 'z^2 - ('y - 2)*'z + 1, 'z)));
}
re(a) = if(type(a) == "t_QUAD", real(a), a);
im(a) = if(type(a) == "t_QUAD", imag(a), 0);
\\ id(a) = P + Q sqrt(DISC)
pq(a) = [(2*re(a) + C1*im(a))/2, im(a)/2];
sgnid(a) = {
  my(v = pq(a), P = v[1], Q = v[2]);
  if(Q == 0, return(sign(P)));
  if(P == 0, return(sign(Q)));
  if(sign(P) == sign(Q), return(sign(P)));
  sign(P) * sign(P^2 - Q^2*DISC);
}
sgnsg(a) = sgnid(conj(a));
isO(a) = denominator(re(a)) == 1 && denominator(im(a)) == 1;
tpos(a) = sgnid(a) > 0 && sgnsg(a) > 0;
\\ float value at id, from the exact rational bound idlo (no cancellation in a + b sqrt(DISC));
\\ used only to choose subdivision points, never for a decision
idf(a) = 1.0 * idlo(a, kfor(a) + 64);
\\ a positive rational with 64 significant bits approximating the real s > 0
rat64(s) = { my(e = exponent(s) - 63); if(s <= 0, error("rat64: s <= 0")); round(s * 2.0^-e) * 2^e; }
\\ rational bounds for id(a), with sqrt(DISC) in [s, s + 2^-k]
sqlo(k) = sqrtint(DISC * 4^k) / 2^k;
idlo(a, k) = my(v = pq(a), s = sqlo(k)); v[1] + min(v[2]*s, v[2]*(s + 2^-k));
idhi(a, k) = my(v = pq(a), s = sqlo(k)); v[1] + max(v[2]*s, v[2]*(s + 2^-k));
q_of(e) = my(c = nfbasistoalg(BNF, e)); c = lift(c); polcoef(c, 0) + polcoef(c, 1)*w;
nf_of(a) = re(a) + im(a)*x;
isunit(a) = isO(a) && abs(norm(a)) == 1;

\\ ------------------------------------------------------------------ geometry
B(G, u, v) = (u~ * G * v);
cross3(u, v) = [u[2]*v[3] - u[3]*v[2], u[3]*v[1] - u[1]*v[3], u[1]*v[2] - u[2]*v[1]]~;
vtx(G, a, b) = cross3(G*a, G*b);              \\ spans a-perp ∩ b-perp
oriented(G, a, b, y) = my(v = vtx(G, a, b)); if(sgnid(B(G, v, y)) > 0, -v, v);
isroot(G, r) = {
  my(n = B(G, r, r), Gr);
  for(j = 1, #r, if(!isO(r[j]), return(0)));
  if(!tpos(n), return(0));
  Gr = G * r;
  for(j = 1, #r, if(!isO(2*Gr[j]/n), return(0)));
  1;
}
\\ m with 4(a.b)^2/(a^2 b^2) = 4cos^2(pi/m) and a.b <= 0; 0 if none (m <= GMAX). The float test
\\ (idf is accurate to about 2^-128) only preselects m; the exact test subst(GPOL[m], t) == 0 decides
coxm(G, a, b) = {
  my(ab = B(G, a, b), t, tf, best = 0);
  if(sgnid(ab) > 0, return(0));
  t = 4*ab^2 / (B(G, a, a)*B(G, b, b));
  if(t == 0, return(2));
  tf = idf(t);
  for(m = 3, GMAX,
    if(abs(tf - 4*cos(Pi/m)^2) < 10^-20 && subst(GPOL[m], 'y, t) == 0, best = m; break));
  best;
}
samedir(u, v) = cross3(u, v) == [0, 0, 0]~;
posmult(u, v) = {   \\ u = theta v with theta > 0 at id ?
  my(k = 0);
  if(!samedir(u, v), return(0));
  for(i = 1, #v, if(v[i] != 0, k = i; break));
  sgnid(u[k]/v[k]) > 0;
}
cosh2(G, p, q) = B(G, p, q)^2 / (B(G, p, p)*B(G, q, q));

\\ ------------------------------------------------------------------ root norms
\\ Totally positive generators of the ideal divisors of (2 det G), one per ideal: under
\\ (N2) these are the root norms up to unit squares (Lemma 3.1 of Paper 1).
NORMCACHE = Map();
normlist(G) = {
  my(dd = 2*matdet(G), key = [re(dd), im(dd)], F, ex, P, out = List(), I, g, t);
  if(mapisdefined(NORMCACHE, key, &out), return(out));
  F = idealfactor(BNF, nf_of(dd));
  P = F[, 1]; ex = F[, 2];
  forvec(e = vector(#P, i, [0, ex[i]]),
    I = 1; for(i = 1, #P, I = idealmul(BNF, I, idealpow(BNF, P[i], e[i])));
    g = bnfisprincipal(BNF, I, 3);
    if(#g[1] > 0 && g[1] != 0*g[1], error("not principal"));
    g = q_of(g[2]);
    t = 0;
    if(NEG,
      foreach([g, -g, EPS*g, -EPS*g], c, if(tpos(c), t = c; break));
      if(t == 0, error("no totally positive generator"));
      listput(out, t),
      \\ no unit of norm -1: an ideal has a totally positive generator iff N(g) > 0, and
      \\ then the root norms up to unit squares are t and EPS*t (U+ = <EPS>, U^2 = <EPS^2>)
      foreach([g, -g], c, if(tpos(c), t = c; break));
      if(t != 0, listput(out, t); listput(out, EPS*t))));
  out = Vec(out);
  mapput(NORMCACHE, key, out);
  out;
}

\\ ------------------------------------------------------------------ exact enumeration
\\ All z in Z^n, z != 0 up to sign, with z~ T z <= C (T rational positive definite).
\\ qfgaussred: z~ T z = sum_i q[i,i] (z_i + sum_{j>i} q[i,j] z_j)^2, exact over Q; the
\\ coordinates are enumerated from z_n down to z_1 with exact remainders; the integer range of
\\ each coordinate is taken from an outward-rounded square root (a superset of the true range).
fprec(i, R) = {
  my(c = 0, s, lo, hi, R2, f);
  for(j = i + 1, FPN, c -= FPQ[i, j]*FPZ[j]);
  s = (sqrtint(floor(R / FPQ[i, i] * 2^80)) + 1) / 2^40;
  lo = ceil(c - s); hi = floor(c + s);
  for(t = lo, hi,
    R2 = R - FPQ[i, i]*(t - c)^2;
    if(R2 >= 0,
      FPZ[i] = t;
      if(i == 1,
        f = 0; forstep(j = FPN, 1, -1, if(FPZ[j] != 0, f = FPZ[j]; break));
        if(f > 0, listput(FPOUT, FPZ~)),
        fprec(i - 1, R2))));
  FPZ[i] = 0;
}
fp(T, C) = {
  FPN = #T; FPQ = qfgaussred(T); FPZ = vector(FPN); FPOUT = List();
  fprec(FPN, C);
  Vec(FPOUT);
}
\\ is T positive definite (exact)?
ispd(T) = {
  my(q = qfgaussred(T));
  for(i = 1, #T, if(q[i, i] <= 0, return(0)));
  1;
}

\\ Z-basis (columns) of L_n = {y in Z^6 : r = E y, 2 G r / n in O^3}
EM(G) = { \\ y -> r = E y (3 x 6, entries in K)
  matrix(3, 6, i, k, if((k + 1)\2 == i, if(k % 2, 1, w), 0));
}
coeffs(v) = { my(out = vector(2*#v)); for(j = 1, #v, out[2*j-1] = re(v[j]); out[2*j] = im(v[j])); out~ };
latn(G, n) = {
  my(E = EM(G), M, d, S, Bn);
  M = matrix(6, 6); for(k = 1, 6, M[, k] = coeffs(2*G*E[, k]/n));
  \\ L_n = Z^6 ∩ M^{-1} Z^6; its dual is Z^6 + M~ Z^6
  d = denominator(M);
  S = mathnf(d * concat(matid(6), M~)) / d;
  Bn = (S^-1)~;
  if(denominator(Bn) != 1, error("latn"));
  Bn;
}
\\ roots r (one per mirror and norm class, up to sign) with delta(r, c) <= Delta, where
\\ delta(r, c) = (r.c)^2 / (r^2 |c^2|) = sinh^2 dist(c, r-perp). c timelike, Delta rational.
roots_near(G, c, Delta) = {
  my(E = EM(G), q0 = B(G, c, c), Gc = G*c, H, A, Bm, Pm, Qm, out = List());
  if(sgnid(q0) >= 0, error("c not timelike"));
  H = G - 2*Gc*Gc~/q0;
  A = E~*H*E; Bm = E~*G*E;
  Pm = matrix(6, 6, k, l, pq(A[k, l])[1] + pq(conj(Bm[k, l]))[1]);
  Qm = matrix(6, 6, k, l, pq(A[k, l])[2] + pq(conj(Bm[k, l]))[2]);
  foreach(normlist(G), n,
    my(Bn = latn(G, n), Pn, Qn, U, P2, Q2, k, T, C, zs, y, r, mq);
    Pn = Bn~*Pm*Bn; Qn = Bn~*Qm*Bn;
    if(DBG, printf(" [lll sizes %d %d]", sizebyte(Pn), sizebyte(Qn)));
    U = qflllgram(Pn + Qn*sqrt(DISC));
    if(DBG, printf(" [lll done]"));
    if(abs(matdet(U)) != 1, error("LLL not unimodular"));
    P2 = U~*Pn*U; Q2 = U~*Qn*U;
    \\ P2 and Q2 can be huge while P2 + Q2 sqrt(DISC) is small, so the perturbation
    \\ 2^-k rowsum|Q2| must be small against 1: start at k = 64 + log2 max rowsum |Q2|
    \\ (any k gives Q- <= Q; this only keeps the ellipsoid close to the true one)
    mq = vecmax(vector(6, i, sum(j = 1, 6, abs(Q2[i, j]))));
    k = 64 + if(mq > 1, logint(ceil(mq), 2) + 1, 0);
    while(1,
      T = P2 + Q2*sqlo(k) - matdiagonal(vector(6, i, sum(j = 1, 6, abs(Q2[i, j])))*2^-k);
      if(ispd(T), break);
      k *= 2; if(k > 65536, error("lower form not positive definite")));
    C = (1 + 2*Delta)*idhi(n, kfor(n)) + idhi(conj(n), kfor(n));
    if(DBG, printf("  n=%s k=%d C=%.3g Tsize=%d", n, k, C, sizebyte(T)); DBGT = getabstime());
    zs = fp(T, C);
    if(DBG, printf(" #z=%d ms=%d\n", #zs, getabstime() - DBGT));
    foreach(zs, z,
      y = Bn*U*z; r = E*y;
      if(B(G, r, r) == n,
        if(sgnid(Delta*n*(-q0) - B(G, r, c)^2) >= 0,
          if(!isroot(G, r), error("root condition"));
          listput(out, r)))));
  Vec(out);
}

\\ ------------------------------------------------------------------ coverings by balls
THRESH = 16;
DBG = 0;   \\ 1: print the size and time of each enumeration
\\ a positive rational combination near the hyperbolic midpoint of p, q (any positive
\\ combination lies on the segment; the choice only affects efficiency)
midp(G, p, q) = { my(s = rat64(sqrt(idf(B(G, q, q))/idf(B(G, p, p))))); s*p + q; }
\\ ceil of an upper bound for max over the points of cosh^2 d(c, p) - 1
\\ precision of sqrt(DISC) adapted to the size of the coefficient of sqrt(DISC)
kfor(a) = my(Q = abs(pq(a)[2])); 64 + if(Q == 0, 0, max(0, logint(numerator(Q) + 1, 2) - logint(denominator(Q), 2)));
ballrad(G, c, pts) = { my(m = 0, e); foreach(pts, p, e = cosh2(G, c, p) - 1; m = max(m, ceil(idhi(e, kfor(e))))); m; }
\\ call f(c, Delta) on balls covering the segment [p, q]; stop early if f returns a string
cover_seg(G, p, q, f, depth = 0) = {
  my(c = midp(G, p, q), D = ballrad(G, c, [p, q]), m, r);
  if(DBG, printf("seg depth %d D %d csize %d\n", depth, D, sizebyte(c)));
  if(D <= THRESH || depth > 60, return(f(c, D)));
  m = midp(G, p, q);
  r = cover_seg(G, p, m, f, depth + 1); if(r != "", return(r));
  cover_seg(G, m, q, f, depth + 1);
}
cover_tri(G, t, f, depth = 0) = {
  my(s1, s2, s3, c, D, e, i, j, best = -1, m, T1, T2, r);
  \\ centre: weights ~ 1/|t_k|
  c = sum(k = 1, 3, rat64(1/sqrt(-idf(B(G, t[k], t[k])))) * t[k]);
  D = ballrad(G, c, t);
  if(D <= THRESH || depth > 60, return(f(c, D)));
  foreach([[1, 2], [1, 3], [2, 3]], e, my(v = idf(cosh2(G, t[e[1]], t[e[2]]))); if(v > best, best = v; i = e[1]; j = e[2]));
  m = midp(G, t[i], t[j]);
  T1 = t; T1[i] = m; T2 = t; T2[j] = m;
  r = cover_tri(G, T1, f, depth + 1); if(r != "", return(r));
  cover_tri(G, T2, f, depth + 1);
}

\\ ------------------------------------------------------------------ the certificates
\\ Proposition 7.2. Returns [ok, reason, angles, vertices].
polygon(G, R) = {
  my(n = #R, ms = vector(n), P = vector(n), p, s, l);
  if(n < 3, return([0, "fewer than 3 roots"]));
  for(i = 1, n, if(!isroot(G, R[i]), return([0, Str("r", i, " not a root")])));
  for(i = 1, n,
    ms[i] = coxm(G, R[i], R[i % n + 1]);
    if(ms[i] < 2, return([0, Str("angle at vertex ", i)]));
    p = vtx(G, R[i], R[i % n + 1]);
    l = if(i + 2 <= n, i + 2, (i + 1) % n + 1);
    s = sgnid(B(G, R[l], p)); if(s == 0, return([0, "degenerate"])); if(s > 0, p = -p);
    if(sgnid(B(G, p, p)) >= 0, return([0, Str("vertex ", i, " not timelike")]));
    for(k = 1, n, if(k != i && k != i % n + 1 && sgnid(B(G, R[k], p)) >= 0,
      return([0, Str("vertex ", i, " not strictly inside wall ", k)])));
    P[i] = p);
  for(i = 1, n, if(sgnid(B(G, P[1], P[i])) >= 0, return([0, "vertices not in one sheet"])));
  [1, "", ms, P];
}
\\ Proposition 7.3, condition (3): fan triangles from c0 = sum of the vertices.
ball_chamber(G, P, c, D) = {
  foreach(roots_near(G, c, D), rt,
    my(s = vector(#P, i, sgnid(B(G, rt, P[i]))));
    if(vecmax(s) > 0 && vecmin(s) < 0, return(Str("mirror ", rt, " meets the interior"))));
  "";
}
chamber(G, R) = {
  my(pol = polygon(G, R), P, n, c0, f, r);
  if(!pol[1], return(pol));
  P = pol[4]; n = #P; c0 = sum(i = 1, n, P[i]);
  f = ((c, D) -> ball_chamber(G, P, c, D));
  for(i = 1, n, r = cover_tri(G, [c0, P[i], P[i % n + 1]], f); if(r != "", return([0, r])));
  [1, "", pol[3], P];
}
\\ number of distinct mirrors through the timelike vertex v
mirrors_at(G, v) = {
  my(rs = roots_near(G, v, 0), lines = List());
  foreach(rs, r, if(sgnid(B(G, r, v)) == 0,
    my(new = 1); foreach(lines, l, if(samedir(l, r), new = 0; break)); if(new, listput(lines, r))));
  #lines;
}
\\ no mirror crosses the open segment (x, v), and x is on no mirror (Lemma 7.4)
ball_seg(G, x, v, c, D) = {
  foreach(roots_near(G, c, D), r,
    my(sx = sgnid(B(G, r, x)), sv = sgnid(B(G, r, v)));
    if(sx == 0, return("x on a mirror"));
    if(sx*sv < 0, return(Str("mirror ", r, " crosses the segment"))));
  "";
}
segclear(G, x, v) = {
  my(f = (c, D) -> ball_seg(G, x, v, c, D));
  cover_seg(G, x, v, f);
}
\\ Proposition 7.5
translation(G, cert) = {
  my(X = cert[1], a = cert[2], b = cert[3], c = cert[4], d = cert[5], g = cert[6], m1, m2, v, v2, r);
  foreach([a, b, c, d], t, if(!isroot(G, t), return([0, "corner root not a root"])));
  m1 = coxm(G, a, b); m2 = coxm(G, c, d);
  if(m1 < 2 || m1 != m2, return([0, Str("angles ", m1, " ", m2)]));
  if(sgnid(B(G, X, X)) >= 0, return([0, "x not timelike"]));
  foreach([a, b, c, d], t, if(sgnid(B(G, t, X)) >= 0, return([0, "x not in the open sectors"])));
  v = oriented(G, a, b, X); v2 = oriented(G, c, d, X);
  if(sgnid(B(G, v, v)) >= 0 || sgnid(B(G, v2, v2)) >= 0, return([0, "vertex not timelike"]));
  if(mirrors_at(G, v) != m1, return([0, "mirror count at v"]));
  if(mirrors_at(G, v2) != m1, return([0, "mirror count at v'"]));
  r = segclear(G, X, v); if(r != "", return([0, Str("(x,v): ", r)]));
  r = segclear(G, X, v2); if(r != "", return([0, Str("(x,v'): ", r)]));
  for(i = 1, 3, for(j = 1, 3, if(!isO(g[i, j]), return([0, "g not integral"]))));
  if(!isunit(matdet(g)), return([0, "det g not a unit"]));
  if(g~*G*g != G, return([0, "g not an isometry"]));
  if(!posmult(g*a, c) || !posmult(g*b, d), return([0, "g does not map the corner roots positively"]));
  if(sgnid(B(G, g*v, v2)) >= 0, return([0, "g does not preserve the sheet"]));
  if(sgnid(trace(g) - 3) <= 0, return([0, "tr g <= 3"]));
  [1, "", m1];
}
isometry(Gf, Gt, phi, sc = 1) = {
  if(!isunit(sc) || !tpos(sc), return([0, "scale not a totally positive unit"]));
  Gf = sc*Gf;
  for(i = 1, 3, for(j = 1, 3, if(!isO(phi[i, j]), return([0, "phi not integral"]))));
  if(!isunit(matdet(phi)), return([0, "det phi not a unit"]));
  if(phi~*Gf*phi != Gt, return([0, "phi^T (s Gfrom) phi != Gto"]));
  [1, ""];
}
\\ chamber invariant (Lemma 4.4): cyclic angles and ideals of the root norms, up to the
\\ dihedral group, and the determinant ideal
idl(a) = Str(idealhnf(BNF, nf_of(a)));
\\ walls and vertices alternate: [norm ideal of r_1, angle at r_1 r_2, norm ideal of r_2, ...];
\\ canonical form = least string over the even rotations of the sequence and of its reversal
invariant(G, R, ms, det) = {
  my(n = #R, s = vector(2*n), rv, cands = List());
  for(i = 1, n, s[2*i - 1] = idl(B(G, R[i], R[i])); s[2*i] = Str(ms[i]));
  rv = Vecrev(s); rv = concat(rv[2..2*n], [rv[1]]);
  for(k = 0, n - 1, foreach([s, rv], u, listput(cands, Str(concat(u[2*k + 1..2*n], u[1..2*k])))));
  Str(idl(det), "|", vecsort(Vec(cands))[1]);
}

\\ ------------------------------------------------------------------ driver
main() = {
  my(recs, F, n = 0, bad = 0, st = Map(), cnt = Map(), invs = List(), refl = Map(), covered = Map(), t0, res, S, msg);
  setring(D);
  recs = readvec(Str("data/indep/records_", D, ".gp"));
  F = Str("data/indep/result_", D, ".txt");
  system(Str("rm -f ", F));   \\ write() appends: start a fresh file
  write(F, Str("# independent check, D = ", D, ", ", #recs, " records"));
  foreach(recs, r,
    t0 = getwalltime();
    res = [1, ""];
    if(r[1] == "L", mapput(st, r[2], r[3]); next);
    if(r[1] == "S", S = r; next);
    if(r[1] == "R", res = polygon(r[3], r[4]); mapput(refl, r[2], 1));
    if(r[1] == "N", res = translation(r[3], r[4]));
    if(r[1] == "C", res = chamber(r[3], r[4]); mapput(covered, r[2], 1);
       if(res[1], listput(invs, invariant(r[3], r[4], res[3], r[5]))));
    if(r[1] == "I", res = isometry(r[4], r[5], r[6], if(#r >= 7, r[7], 1)); mapput(covered, r[2], 1));
    n++; if(!res[1], bad++);
    mapput(cnt, r[1], if(mapisdefined(cnt, r[1]), mapget(cnt, r[1]), 0) + 1);
    write(F, Str(r[1], "\t", r[2], "\t", if(res[1], "ok", Str("FAIL ", res[2])), "\t", strprintf("%.2f", (getwalltime() - t0)/1000.)));
  );
  \\ bookkeeping: totals, every reflective candidate in a class, invariants pairwise distinct
  my(nrefl = 0, nnon = 0, ninv = #invs, distinct);
  foreach(Mat(st)[, 2], s, if(s == "reflective", nrefl++, if(s == "nonreflective", nnon++)));
  distinct = (#Set(Vec(invs)) == ninv);
  my(uncovered = 0);
  foreach(Mat(refl)[, 1], l, if(!mapisdefined(covered, l), uncovered++));
  msg = Str("SUMMARY D=", D, " checked=", n, " failed=", bad,
            " candidates=", #st, "/", S[2], " reflective=", nrefl, "/", S[3], " nonreflective=", nnon, "/", S[4],
            " classes=", ninv, "/", S[5], " invariants_distinct=", distinct,
            " reflective_not_in_a_class=", uncovered, " counts=", Mat(cnt));
  write(F, msg); print(msg);
}
