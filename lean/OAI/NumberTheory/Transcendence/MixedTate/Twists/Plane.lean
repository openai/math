module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupJoint
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupGalois
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Sign periods via Frobenius comparison

We use P1 joint geometric systems and their comparison theorem.
If two weight-one holomorphic classes are placed in such systems
in planes with matching Frobenius traces, then their plus periods
match up to rational factors; likewise minus.

More precisely, take v, with w its image under complex conjugation.
Then entries of v+w lie on one rational line. This line is determined
by the Frobenius traces.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Groups MumfordTate MumfordTate.CForms

variable {n : Type}

def cols (v : n → ℂ) : Matrix n (Fin 2) ℂ := .of (fun i => ![v i, conj (v i)])

/-- Vector in a weight-one plane. -/
structure Hol [DecidableEq n] [Fintype n] (X : Sys ⊥ n) (v : n → ℂ) : Prop where
  nonzero : v ≠ 0
  rational : IsRationalPoint ℚ (X.jump kappa)
  jump (σ : GalC) : (X.jump σ).val *ᵥ twist σ v = v
  hod (t : HT) : (X.T (.hod t)).val *ᵥ v = t.1.val • v
  hod' (t : HT) : (X.T (.hod t)).val *ᵥ twist kappa v = t.2.val • twist kappa v

lemma cols_mulVec (v : n → ℂ) (x) :
    cols v *ᵥ x = x 0 • v + x 1 • twist kappa v := by
  funext i
  change _ = _ * v i + _ * conj (v i)
  simp [mulVec, dotProduct, cols, Fin.sum_univ_two, mul_comm]

variable [DecidableEq n] [Fintype n] {X : Sys ⊥ n} {v : n → ℂ}

namespace Hol
variable (h : Hol X v)
include h

lemma injective : Function.Injective (cols v).mulVec := by
  change Function.Injective (cols v).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  change cols v *ᵥ x = 0 at hx
  rw [cols_mulVec] at hx
  have hh := congrArg ((X.T (.hod (-1,1))).val *ᵥ ·) hx
  rw [mulVec_add, mulVec_smul, mulVec_smul, h.hod, h.hod', mulVec_zero] at hh
  have hz := congrArg₂ (· - ·) hx hh
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg,
    add_sub_add_right_eq_sub, sub_zero, sub_neg_eq_add, ← add_smul] at hz
  have h0 := (smul_eq_zero.mp hz).resolve_right h.nonzero
  have h0 : x 0 = 0 := by linear_combination h0/2
  rw [h0, zero_smul, zero_add] at hx
  have h1 := (smul_eq_zero.mp hx).resolve_right (fun e => h.nonzero (by
    rw [← h.jump kappa, e, mulVec_zero]))
  funext i; fin_cases i
  · exact h0
  · exact h1

lemma c_fixed (σ) : twist σ (X.jump kappa).val = (X.jump kappa).val :=
  congrArg Units.val (h.rational σ (.rat σ))

lemma bar : (X.jump kappa).val *ᵥ v = twist kappa v := by
  have e := congrArg (twist kappa) (h.jump kappa)
  rw [twist_matrix_mulVec, h.c_fixed, show twist kappa (twist kappa v) = v from
    twist_symm_twist kappa v] at e
  exact e

lemma exists_sign (s : ℂ) : ∃ i, v i + s * (starRingEnd ℂ) (v i) ≠ 0 := by
  by_contra! hz
  have e : ![1,s] = 0 := h.injective (by
    rw [cols_mulVec, mulVec_zero]
    change (1:ℂ) • v + _ = 0
    rw [one_smul]
    exact funext hz)
  exact one_ne_zero (congrFun e 0 : (1:ℂ) = 0)

end Hol

structure Matches (X : Sys ⊥ n) (v : n → ℂ) (a : ℕ → ℂ) : Prop where
  hol : Hol X v
  stable (ℓ σ) : ∃ m : Mat, (X.rho ℓ σ).val * cols v = cols v * m
  trace (ℓ) : ForFrob fun p σ =>
    ∀ m : Mat, (X.rho ℓ σ).val * cols v = cols v * m → m.trace = a p

variable {a : ℕ → ℂ} {J : Joint} {R : Rep J (Fin 2)} {I : Inclusion X J}

namespace Matches
variable (h : Matches X v a)
include h

lemma lift (I : Inclusion X J) : ∃ R, I.Lift (cols v) R :=
  I.exists_lift h.hol.injective ⟨2,Nat.prime_two⟩ (h.stable _)

variable (l : I.Lift (cols v) R)
include l

private lemma good (ℓ : Nat.Primes) :
    goodF (fun p σ => (R.a (J.gal ℓ σ)).trace = a p) := by
  unfold goodF ForFrob
  filter_upwards [h.trace ℓ] with p hp i σ e
  exact hp i σ e _ (l.action (I.rho ℓ σ))

lemma diag : R.a (J.h (1,-1)) = diagonal ![1,-1] := by
  apply l.eq (I.hod _)
  ext i k
  rw [mul_diagonal]
  fin_cases k
  · exact (congrFun (h.hol.hod _) i).trans (mul_comm _ _)
  · exact (congrFun (h.hol.hod' _) i).trans (mul_comm _ _)

lemma swap : R.a J.c = !![0,1;1,0] := by
  apply l.eq (I.jump _)
  ext i k
  conv_rhs => rw [mul_apply, Fin.sum_univ_two]
  fin_cases k
  · exact (congrFun h.hol.bar i).trans (show (cols v) i 1 = _ by simp)
  · exact (congrFun (h.hol.jump kappa) i).trans (show (cols v) i 0 = _ by simp)

lemma scale (σ : GalC) (s : ℤ) (hs : s = 1 ∨ s = -1) (i) :
    σ (v i + s * conj (v i)) =
      (R.a ((J.j σ)⁻¹) 0 0 + s * R.a ((J.j σ)⁻¹) 1 0) *
        (v i + s * conj (v i)) := by
  let m := R.a ((J.j σ)⁻¹)
  have eq : (X.jump σ).val * (cols v * m) = cols v := by
    rw [← Matrix.mul_assoc, l.action (I.jump σ), Matrix.mul_assoc,
      R.inv_right, Matrix.mul_one]
  have e : twist σ v = m 0 0 • v + m 1 0 • twist kappa v := by
    refine Eq.trans ?_ (cols_mulVec v (m.col 0))
    apply minj_gl (X.jump σ)
    rw [h.hol.jump]
    exact congrArg (·.col 0) eq.symm
  have e' : twist σ (twist kappa v) = m 0 0 • twist kappa v + m 1 0 • v := by
    calc
      _ = (X.jump kappa).val *ᵥ twist σ v := by
        rw [← h.hol.bar, twist_matrix_mulVec, h.hol.c_fixed]
      _ = _ := by rw [e, mulVec_add, mulVec_smul, mulVec_smul, h.hol.jump, h.hol.bar]
  rw [map_add, map_mul, map_intCast]
  change twist σ v i + s * twist σ (twist kappa v) i =
    (m 0 0 + s * m 1 0) * (v i + s * twist kappa v i)
  rw [e, e']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs with rfl|rfl <;> push_cast <;> ring

end Matches

variable {m : Type} [DecidableEq m] [Fintype m] {Y : Sys ⊥ m} {w : m → ℂ}
variable {S : Rep J (Fin 2)} {K : Inclusion Y J}
variable [Arith.Local.FrobeniusDensity]

namespace Matches

lemma rep_eq (hv : Matches X v a) (hw : Matches Y w a)
    (hv' : I.Lift (cols v) R) (hw' : K.Lift (cols w) S) (x) : R.a x = S.a x := by
  let ℓ : Nat.Primes := ⟨2,Nat.prime_two⟩
  have tr : ∀ x, (R.a x).trace = (S.a x).trace :=
    J.extend_frob ℓ (R.reg_trace.zClosed_eq S.reg_trace)
      (((hv.good hv' ℓ).and (hw.good hw' ℓ)).mono (fun _ _ h => h.1.trans h.2.symm))
  have d (x) : R.a x 0 0 = S.a x 0 0 ∧ R.a x 1 1 = S.a x 1 1 := by
    have t := tr x
    have u := tr (x * J.h (1,-1))
    rw [trace_fin_two, trace_fin_two] at t u
    rw [map_mul, map_mul, hv.diag hv', hw.diag hw'] at u
    simp at u
    constructor
    · linear_combination (t+u)/2
    · linear_combination (t-u)/2
  have u := d (x * J.c)
  rw [map_mul, map_mul, hv.swap hv', hw.swap hw'] at u
  simp [mul_apply, Fin.sum_univ_two] at u
  ext i j
  fin_cases i <;> fin_cases j
  · exact (d x).1
  · exact u.1
  · exact u.2
  · exact (d x).2

variable {geo : GeoPred} {t : Sys ⊥ Unit}

/-- Ratio of any two entries with matching signs is rational. -/
theorem ratio (hv : Matches X v a) (hw : Matches Y w a)
    (h : Inputs geo t) (hx : geo ⊥ X) (hy : geo ⊥ Y)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (i j) :
    ∃ r : ℚ, (r : ℂ) = (v i + s * conj (v i)) / (w j + s * conj (w j)) := by
  let D : Bool → Joint → Prop
    | true, J => Nonempty (Inclusion X J)
    | false, J => Nonempty (Inclusion Y J)
  obtain ⟨J,hJ⟩ := h.simultaneous (fun M => M.regular_action) D (by
    rintro (_|_)
    · exact ⟨.of _, Y, hy, fun _ i => ⟨i⟩⟩
    · exact ⟨.of _, X, hx, fun _ i => ⟨i⟩⟩)
  obtain ⟨I⟩ := hJ true
  obtain ⟨K⟩ := hJ false
  obtain ⟨R,hr⟩ := hv.lift I
  obtain ⟨S,hs'⟩ := hw.lift K
  apply (isRationalPoint_iff (K := ℚ)).mp
  intro σ _
  change σ _ = _
  by_cases e : w j + s * conj (w j) = 0
  · rw [e, div_zero, map_zero]
  rw [map_div₀]
  refine (div_eq_div_iff ((map_ne_zero σ).mpr e) e).mpr ?_
  rw [hv.scale hr σ s hs, hw.scale hs' σ s hs, hv.rep_eq hw hr hs']
  ring

end Matches

end OAI.NumberTheory.Transcendence.MixedTate.Twists
