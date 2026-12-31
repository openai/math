module

public import OAI.NumberTheory.Langlands.SplitBook.SplitBasic
import OAI.NumberTheory.Langlands.SplitBook.SplitEq
import Mathlib.Tactic.Abel

/-!
# Graph cancellation in a split book

Generic identities for translating a graph summand to a graph independent of
one coefficient (`tilt`), and removing padding from a graph whose slope is split
on a designated section (`unpad`). Further removing the first component of
an upper triangular graph leaves just the defect summand (`cascade`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

namespace Turns

open Langlands

variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S]

variable {a b : R} (P : SplitBook R S)

lemma same_pos (ab : a * b = b) (ba : b * a = a) : P.pos a = P.pos b := by
  apply P.pos_eq_of_mul _ _ ⟨b, ab⟩ ⟨a, ba⟩
  · exact ⟨b, by rw [ab, ba]⟩
  · exact ⟨a, by rw [ba, ab]⟩

variable [CAT0Cone S]

lemma opp (ab : a * b = a) (ba : b * a = b) : ConeOpposite (P.pos a) (P.neg b) :=
  P.dual (by rw [mul_assoc, ba, ab]) (by rw [mul_assoc, ab, ba])

lemma tilt {p q r : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (pq : p * q = 0) (qp : q * p = 0)
    (rq : r * q = r) (pr : p * r = r) :
    coneAdd (P.pos (q + r)) (P.pos p) = coneAdd (P.pos q) (P.pos p) := by
  have rp : r * p = 0 := by rw [← rq, mul_assoc, qp, mul_zero]
  have qr : q * r = 0 := by rw [← pr, ← mul_assoc, qp, zero_mul]
  have rr : r * r = 0 := by rw [← mul_zero r, ← qr, ← mul_assoc, rq]
  have a : IsIdempotentElem (p - r) := by
    simp [IsIdempotentElem, sub_mul, mul_sub, hp.eq, pr, rp, rr]
  have b : IsIdempotentElem (q + r) := by
    simp [IsIdempotentElem, add_mul, mul_add, hq.eq, rq, qr, rr]
  have x := same_pos P (a := p) (b := p - r) (by rw [mul_sub, hp.eq, pr])
    (by rw [sub_mul, hp.eq, rp, sub_zero])
  conv_lhs => rw [x, ← P.pos_add b a (by simp [add_mul, mul_sub, qp, qr, rp, rr])
      (by simp [mul_add, sub_mul, pq, pr, rq, rr])]
  rw [show q + r + (p - r) = q + p by abel, P.pos_add hq hp qp pq]

/-- Remove padding via a section. Here $u$ is the pad summand, $n$ a map
out of that summand into its exterior, and the restriction of $n$ to $h$
within $u$ is split by $m$ (hence $n m$ projects onto the range of $n$). -/
lemma unpad {u n h m : R} (hu : IsIdempotentElem u)
    (uh : u * h = h)
    (nu : n * u = n) (un : u * n = 0)
    (hm : h * m = m) (mu : m * u = 0)
    (nmn : n * m * n = n) (mnh : m * n * h = h) :
    coneAdd (coneAdd (P.pos (u + n)) (P.pos h)) (P.neg u) = P.pos (n * m) := by
  have nn : n * n = 0 := by rw [← mul_zero n, ← un, ← mul_assoc, nu]
  have mh : m * h = 0 := by rw [← uh, ← mul_assoc, mu, zero_mul]
  let g := u + n
  let j := u + n * m
  -- f is the retraction to h killing the graph. Its complement in j
  -- has the same range as g.
  let f := m * n - m
  have nm : IsIdempotentElem (n * m) := by
    rw [IsIdempotentElem, ← mul_assoc, nmn]
  have nu' : n * m * u = 0 := by rw [mul_assoc, mu, mul_zero]
  have un' : u * (n * m) = 0 := by rw [← mul_assoc, un, zero_mul]
  have jj : IsIdempotentElem j := hu.add_of_orth nm un' nu'
  have jg : j * g = g := by
    dsimp only [j, g]
    simp only [add_mul, mul_add, hu.eq, un, nu', nmn, add_zero, zero_add]
  have gj : g * j = g := by
    have a : n * (n * m) = 0 := by rw [← mul_assoc, nn, zero_mul]
    simp [g, j, add_mul, mul_add, hu.eq, nu, un', a]
  have fg : f * g = 0 := by
    simp [f, g, sub_mul, mul_add, mul_assoc, nn, nu, mu]
  have fh : f * h = h := by simp [f, sub_mul, mnh, mh]
  have hf : h * f = f := by simp [f, mul_sub, ← mul_assoc, hm]
  have uf : u * f = f := by rw [← hf, ← mul_assoc, uh]
  have jf : j * f = f := by rw [← uf, ← mul_assoc, show j * u = u by simp [j, add_mul, hu.eq, nu']]
  have ff : IsIdempotentElem f := by
    rw [IsIdempotentElem]
    calc
      _ = f * (h * f) := by rw [hf]
      _ = f := by rw [← mul_assoc, fh, hf]
  have nf : n * f = n - n * m := by simp [f, mul_sub, ← mul_assoc, nmn]
  have comp : g * (j - f) = j - f := by
    rw [mul_sub, gj]
    dsimp only [g]
    rw [add_mul, uf, nf]
    dsimp only [j]
    abel
  have comp' : (j - f) * g = g := by rw [sub_mul, jg, fg, sub_zero]
  have cf : (j - f) * f = 0 := by rw [sub_mul, jf, ff.eq, sub_self]
  have fc : f * (j - f) = 0 := by rw [← comp, ← mul_assoc, fg, zero_mul]
  have hc : IsIdempotentElem (j - f) := by
    rw [IsIdempotentElem, sub_mul, fc, mul_sub, jj.eq, jf, sub_zero]
  change coneAdd (coneAdd (P.pos g) (P.pos h)) _ = _
  rw [same_pos P comp comp', same_pos P hf fh, ← P.pos_add hc ff cf fc, sub_add_cancel]
  rw [show j = u + n * m from rfl, P.pos_add hu nm un' nu', coneAdd_comm (P.pos u)]
  exact (P.pos_transverse hu nm.vreg un').parallel.cancel

/-- A triangular instance:
$n=q+rq+d$ into two separate sectors, with sections
$k,l$ respectively. $j$ is the defect-side source slice ($ld$),
and on $h-j$ the first map $q$ is split by $k$. -/
structure Cascade (u h q d k l r j : R) : Prop where
  hu : IsIdempotentElem u
  uh : u * h = h
  uq : u * q = 0
  ud : u * d = 0
  ur : u * r = 0
  qu : q * u = q
  du : d * u = d
  ku : k * u = 0
  lu : l * u = 0
  ru : r * u = 0
  kd : k * d = 0
  lq : l * q = 0
  kr : k * r = 0
  rd : r * d = 0
  rr : r * r = 0
  hk : h * k = k
  hl : h * l = l
  qkq : q * k * q = q
  kq : k * q * (h - j) = h - j
  dld : d * l * d = d
  ld : l * d = j
  jh : j * h = j
  dk : d * k = 0

lemma cascade {u h q d k l r j : R} (c : Cascade u h q d k l r j) :
    coneAdd (coneAdd (coneAdd (P.pos (u + (q + r * q + d))) (P.pos h)) (P.neg u))
      (P.neg (q * k)) = P.pos (d * l) := by
  let t := q + r * q
  let n := t + d
  let v := l - l * r
  let m := k + (v - k * q * v)
  have vu : v * u = 0 := by simp [v, sub_mul, mul_assoc, c.ru, c.lu]
  have hv : h * v = v := by simp [v, mul_sub, ← mul_assoc, c.hl]
  have vd : v * d = j := by simp [v, sub_mul, mul_assoc, c.ld, c.rd]
  have rt : r * t = r * q := by simp [t, mul_add, ← mul_assoc, c.rr]
  have vt : v * t = 0 := by
    dsimp only [v]
    rw [sub_mul, mul_assoc, rt]
    simp [t, mul_add, c.lq]
  have vn : v * n = j := by simp [n, mul_add, vt, vd]
  have kt : k * t = k * q := by simp [t, mul_add, ← mul_assoc, c.kr]
  have kn : k * n = k * q := by simp [n, mul_add, kt, c.kd]
  have nk : n * k = t * k := by simp [n, add_mul, c.dk]
  have tkq : t * k * q = t := by
    dsimp only [t]
    rw [add_mul, add_mul, mul_assoc r, mul_assoc r, c.qkq]
  -- m is a section on h, and n * m splits into a q-graph and a defect part.
  have dv : d * v * d = d := by rw [mul_assoc, vd, ← c.ld, ← mul_assoc, c.dld]
  have nm : n * m = t * k + d * v := by
    dsimp only [m]
    rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, nk, tkq]
    rw [add_mul t d, add_sub_cancel_left]
  have reduce : coneAdd (coneAdd (P.pos (u + n)) (P.pos h)) (P.neg u) =
      P.pos (t * k + d * v) := by
    rw [← nm]
    apply unpad P c.hu c.uh
    · simp [n, t, add_mul, mul_assoc, c.qu, c.du]
    · simp [n, t, mul_add, ← mul_assoc, c.uq, c.ud, c.ur]
    · simp [m, mul_add, mul_sub, ← mul_assoc, c.hk, hv]
    · simp [m, add_mul, sub_mul, mul_assoc, c.ku, vu]
    · rw [nm, add_mul, mul_assoc t, kn, ← mul_assoc, tkq, mul_assoc, vn, ← c.ld,
        ← mul_assoc, c.dld]
    · dsimp only [m]
      rw [add_mul, sub_mul, kn, vn, mul_assoc (k * q), vn, add_mul, sub_mul, c.jh,
        mul_assoc (k * q), c.jh, ← add_sub_assoc, add_sub_right_comm,
        ← mul_sub, c.kq, sub_add_cancel]
  -- These two range projections are orthogonal; cancel the q-graph.
  have a : IsIdempotentElem (t * k) := by
    rw [IsIdempotentElem, ← mul_assoc, mul_assoc _ k t, kt, ← mul_assoc t k, tkq]
  have b : IsIdempotentElem (d * v) := by rw [IsIdempotentElem, ← mul_assoc, dv]
  have y : IsIdempotentElem (q * k) := by rw [IsIdempotentElem, ← mul_assoc, c.qkq]
  have sep (w : R) : w * k * (d * v) = 0 := by
    rw [← mul_assoc, mul_assoc w, c.kd, mul_zero, zero_mul]
  rw [reduce, P.pos_add a b (sep _) (by rw [← mul_assoc, mul_assoc d, vt, mul_zero, zero_mul]),
    coneAdd_comm (P.pos (t * k))]
  have op := opp P
    (by rw [← mul_assoc (t * k) q k, tkq])
    (by rw [← mul_assoc, mul_assoc q, kt, ← mul_assoc q, c.qkq])
  rw [(P.pos_transverse_of a.vreg y.vreg op b.vreg (sep _)).parallel.cancel]
  exact same_pos P (by rw [← mul_assoc, dv]) (by rw [← mul_assoc, c.dld])

end Turns

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
