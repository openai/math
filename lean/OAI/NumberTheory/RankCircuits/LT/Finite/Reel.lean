module

public import OAI.NumberTheory.RankCircuits.LT.Match.Adams
import Mathlib.Tactic.Abel

public section

namespace OAI.NumberTheory.RankCircuits.LT

variable {R : Type*} [Ring R]

private abbrev Law (t z : R) (P : ℕ → R) : Prop :=
  ∀ n, P (n+2) = t * P (n+1) - z * P n

private theorem diffLaw {t z r : R} {P : ℕ → R} (h : Law t z P)
    (hr : ∀ x, Commute r x) : Law t z (fun n => P (n+2) - r * P n) := by
  intro n
  dsimp only
  rw [h (n+2)]
  change t * P (n+3) - z * P (n+2) - r * P (n+2) =
    t * (P (n+3) - _) - _
  conv => lhs; rhs; rw [h, mul_sub, (hr t).left_comm, (hr z).left_comm]
  rw [mul_sub, mul_sub, sub_sub_sub_comm]

private theorem relate {e t z b : R} (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x)
    (P C : ℕ → R) (p : Law t z P) (c : Law t z C)
    (p0 : P 0 = (1 + b) * e) (c0 : C 0 = 2 * e)
    (p1 : P 1 = t * e) (c1 : C 1 = t * e) (n : ℕ) :
    P (n+2) - z * P n = C (n+2) - z * b * C n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [p, c, p0, c0, Nat.zero_add, p1, c1, mul_assoc z b]
    simp only [two_mul, add_mul, one_mul, mul_add]
    abel
  | one =>
    rw [p, c, p 0, c 0, p0, c0, p1, c1,
      mul_sub, mul_sub, (hz t).symm.left_comm, (hz t).symm.left_comm,
      mul_assoc z b, (hb t).left_comm]
    simp only [two_mul, add_mul, one_mul, mul_add]
    abel
  | more n h h' =>
    refine (diffLaw p hz n).trans (Eq.trans ?_
      (diffLaw c (fun x => (hz x).mul_left (hb x)) n).symm)
    dsimp only
    rw [h, h']

variable {M : Type*} [AddCommGroup M]

private theorem telescope (τ : R →+ M) (D E : ℕ → R) (r : R) (hr : ∀ x, Commute r x)
    (h : ∀ c, (∀ x, Commute c x) → ∀ n, τ (c * (D (n+2) - r * D n)) =
      τ (c * (E (n+2) - r * E n)))
    (n k : ℕ) :
    τ (D (n+2*k) - r ^ k * D n) = τ (E (n+2*k) - r ^ k * E n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show n + 2 * (k+1) = n + 2 + 2*k by omega]
    have factor (a b d : R) : τ (a - r ^ (k+1) * d) =
        τ (a - r ^ k * b) + τ (r ^ k * (b - r * d)) := by
      rw [← map_add, mul_sub, pow_succ, mul_assoc, ← add_sub_assoc, sub_add_cancel]
    rw [factor _ (D (n+2)), factor _ (E (n+2)), ih, h _ (fun x => (hr x).pow_left k)]

/-- Iwahori vs spherical reel.

`u` = normalized Iwahori operator, `f` = Iwahori idempotent.
`t` = normalized spherical, `e` = spherical idempotent.
`z` = central uniformizer; `b` = inverse residue cardinality.
Assume only a rank identity and basic relations. -/
theorem cocenter_reel (τ : R →+ M) (e f t u z b : R)
    (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x)
    (ee : e * e = e) (ef : e * f = e) (uf : u * f = u)
    (compress : ((1 + b) * e) * u * e = t * e)
    (rank : u * u - z * b * f = u * ((1 + b) * e) * u - z * ((1 + b) * e))
    (cyce : ∀ x, τ (e * x) = τ (x * e))
    (cycu : ∀ x, τ (u * x) = τ (x * u))
    (n k : ℕ) :
    τ ((u ^ (n+2*k) - (z * b)^k * u^n) * f) =
      τ ((adams (n+2*k) t z - (z * b)^k * adams n t z) * e) := by
  rw [sub_mul, sub_mul, mul_assoc, mul_assoc ((z*b)^k)]
  refine telescope τ (fun i => u^i * f) (fun i => adams i t z * e)
    _ (fun x => (hz x).mul_left (hb x)) ?_ n k
  let a := (1 + b) * e
  have ae : a * e = a := by unfold a; rw [mul_assoc, ee]
  have qa (x) : Commute (1 + b) x := (Commute.one_left x).add_left (hb x)
  change a * _ * _ = _ at compress
  -- Multiply the rank identity by a on the left.
  have half : a * (u * u) = t * (a * u) - z * a := by
    have qa' : a * a = (1 + b) * a := (qa a).symm.left_comm e |>.trans (by rw [ae])
    have tu : a * u * a = t * a := (qa (a*u)).symm.left_comm e |>.trans (by
      rw [compress]
      exact (qa t).left_comm e)
    rw [sub_eq_iff_eq_add.mp rank, mul_add, mul_sub]
    change a * (u * a * u) - a * (z * a) + _ = _
    rw [← mul_assoc a, ← mul_assoc a, tu, (hz a).symm.left_comm, qa',
      mul_assoc z b, (hz a).symm.left_comm, (hb a).symm.left_comm]
    have af : a * f = a := by unfold a; rw [mul_assoc, ef]
    rw [af, mul_assoc, add_mul, one_mul, mul_add]
    abel

  -- P = a u^n e has the same recurrence as Adams, but
  -- asymmetric initial condition.
  let P (i) := a * u^i * e
  have p : Law t z P := by
    intro i
    dsimp only [P]
    rw [add_comm i 2, pow_add, sq, ← mul_assoc a, half, pow_succ']
    simp only [mul_assoc, sub_mul]
  have q := relate hz hb P (fun i => adams i t z * e) p
    (by intro i; dsimp; rw [adams_add_two, sub_mul, mul_assoc, mul_assoc])
    (by simp [P, ae]; rfl) (by simp) (by simpa [P] using compress) (by simp)

  -- Rotate both defect terms through the spherical projector.
  have cycle (d : R) (hd : ∀ x, Commute d x) (i : ℕ) :
      τ (d * u^i * a) = τ (d * P i) := by
    have slide (x : R) : τ (x * e) = τ (e * (x * e)) := by
      rw [cyce, mul_assoc, ee]
    dsimp only [P, a]
    rw [← mul_assoc, slide, ← mul_assoc e, mul_assoc d, (hd e).symm.left_comm,
      (qa _).symm.eq, (qa e).symm.left_comm]
    simp only [mul_assoc]
  intro c hc i
  rw [← q i]
  have pair :
      u^(i+2) * f - z * b * (u^i * f) =
      u^i * u * a * u - z * (u^i * a) := by
    rw [pow_add, sq, mul_assoc, mul_assoc, uf,
      ((hz _).mul_left (hb _)).left_comm,
      ← mul_sub, rank, mul_sub,
      (hz _).symm.left_comm, ← mul_assoc, ← mul_assoc]
  rw [pair, mul_sub, map_sub, mul_sub, map_sub]
  congr 1
  · rw [← mul_assoc c, ← cycu, (hc u).symm.left_comm, ← mul_assoc u,
      ← pow_succ, ← pow_succ', ← mul_assoc, cycle _ hc]
  · rw [← mul_assoc c, ← mul_assoc, cycle _ (fun x => (hc x).mul_left (hz x)), mul_assoc]

end OAI.NumberTheory.RankCircuits.LT
