module
public import OAI.NumberTheory.ShaAV.MX.RI.Correction

/-!
# Efficient template from line interpolation

Suppose we have representations in degree `R+q` prescribing
coefficients through order `R*e` on the distinguished axis, at a
cost quadratic in `R+1`. We turn these into prescriptions through
**weight** `R*e`, at cubic cost.

Indeed, to prescribe `x^d`, write `x^d = x^μ x^j`, transverse times
axial. Allocate `degree μ` to a representation of `x^μ`. The
remaining degree suffices for an axis prescription, thanks to the
transverse weight `e`. All errors to correct have strictly higher
transverse degree.
-/

namespace SAV.MX.RI.Alphabet

noncomputable section

open MvPowerSeries Finsupp Taylor

variable {σ : Type} {e : ℕ}

public lemma wt_axis (z : σ) (e k : ℕ) :
    weight (weights z e) (single z k) = k := by
  rw [weight_single, weights_self, smul_eq_mul, mul_one]


private lemma wt_erase (z : σ) (e : ℕ) (d : σ →₀ ℕ) :
    weight (weights z e) (d.erase z) = (d.erase z).degree * e := by
  rw [weight_apply, degree_apply]
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : i ≠ z := by rintro rfl; simp at hi
  dsimp only
  rw [weights_of_ne e h, smul_eq_mul]

public lemma wt_decomp (z : σ) (e : ℕ) (d : σ →₀ ℕ) :
    weight (weights z e) d = (d.erase z).degree * e + d z := by
  nth_rw 1 [← erase_add_single z d]
  rw [map_add, wt_erase, wt_axis]

public lemma degree_decomp (z : σ) (d : σ →₀ ℕ) :
    d.degree = (d.erase z).degree + d z := by
  nth_rw 1 [← erase_add_single z d]
  rw [map_add, degree_single]

variable {ι : Type} [Fintype ι]

/-- Alphabet supporting short axis interpolation. -/
public structure Axis (A : Alphabet ι σ) (z : σ) (e q : ℕ) (C L : ℝ) : Prop
    extends A.Basis C where
  nn : 0 ≤ L
  interp : ∀ r j : ℕ, j ≤ r*e → ∃ f, A.Spells (r+q) (L * (r+1 : ℝ)^2) f ∧
    ∀ i : ℕ, i ≤ r*e → coeff (single z i) f = if i = j then 1 else 0

variable {A : Alphabet ι σ} {z : σ} {q : ℕ} {C L : ℝ}
variable [Fintype σ] [NeZero e]

/-- Budget step for the transverse-degree recursion. -/
@[expose] public def tax (σ : Type) [Fintype σ] (C L q e R : ℝ) : ℝ :=
  charge σ C (R+q) (L * (R+1)^2) (R*e)

omit [NeZero e] in
public lemma Axis.tax_nonneg (h : A.Axis z e q C L) (R : ℕ) :
    0 ≤ tax σ C L q e R := by
  have := h.nn
  exact charge_nonneg h.nonneg (by positivity) (by positivity) (by positivity)

omit [Fintype σ] in
private lemma transverse_bound {R : ℕ} {d : σ →₀ ℕ}
    (hd : d.weight (weights z e) ≤ R*e) :
    (d.erase z).degree ≤ R := by
  rw [wt_decomp] at hd
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right ..).trans hd) (NeZero.pos _)

private lemma template_aux (h : A.Axis z e q C L) (R : ℕ)
    (b : ℕ) {d : σ →₀ ℕ} (hd : d.weight (weights z e) ≤ R*e)
    (hb : R+1 ≤ (d.erase z).degree + b) :
    A.Jet (R+q) (tax σ C L q e R * b) (weights z e) (R*e) (monomial d 1) := by
  induction b generalizing d with
  | zero => have := transverse_bound hd; omega
  | succ b ih =>
    let μ := d.erase z
    obtain ⟨r,hr⟩ : ∃ r, R = μ.degree + r := Nat.exists_eq_add_of_le (transverse_bound hd)
    have hd' : d z ≤ r*e := by
      rw [wt_decomp, hr, add_mul] at hd
      exact Nat.le_of_add_le_add_left hd
    obtain ⟨f,hf,hi⟩ := h.interp r (d z) hd'
    have hC := h.nonneg
    have hL := h.nn
    have htax := h.tax_nonneg R
    have hrR : r ≤ R := by omega
    have hcost : L * (r+1 : ℝ)^2 ≤ L * (R+1 : ℝ)^2 := by gcongr
    rw [← erase_add_single z d, Nat.cast_succ, mul_add, mul_one]
    apply h.toGrowth.repair hf μ _ (by simp [hi _ hd'])
    · have hp := (h.toBasis.monomial (le_refl μ.degree)).mul hf
      rw [← add_assoc, ← hr] at hp
      refine (hp.jet _ _).mono ?_
      have hx : C * μ.degree ≤ C * (R+q+R*e : ℝ) := by
        gcongr
        exact_mod_cast (show μ.degree ≤ R+q+R*e by omega)
      have hp' := mul_nonneg htax (Nat.cast_nonneg (α := ℝ) b)
      have ht : 0 ≤ (R*e : ℝ) + Fintype.card σ := by positivity
      unfold tax charge at *
      linarith only [hx, hcost, hp', ht]
    · intro u hu hne hfu
      have huw := hu
      rw [map_add, wt_erase, hr, add_mul] at huw
      have huw' : u.weight (weights z e) ≤ r*e := Nat.le_of_add_le_add_left huw
      have hpos : 0 < (u.erase z).degree := by
        by_contra! hz
        have he : single z (u z) = u := by
          simpa [(degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hz)] using erase_add_single z u
        rw [← he, wt_axis] at huw'
        apply hfu
        rw [← he, hi _ huw', if_neg]
        exact fun hh ↦ hne (he.symm.trans (by rw [hh]))
      have hb' : R+1 ≤ ((μ+u).erase z).degree + b := by
        unfold μ
        rw [erase_add, erase_idem, map_add]
        omega
      refine (ih hu hb').mono ?_
      rw [le_sub_iff_add_le]
      apply add_le_add le_rfl
      refine charge_le hC (by push_cast; gcongr) hcost ?_
      exact_mod_cast (degree_le_weight (weights_pos z (NeZero.pos e)) u).trans
        (huw'.trans (Nat.mul_le_mul_right e hrR))

@[expose] public def setupCost (σ : Type) [Fintype σ] (C L q e R : ℝ) : ℝ :=
  tax σ C L q e R * (R+1)

omit [NeZero e] in
public lemma Axis.setupCost_nonneg (h : A.Axis z e q C L) (R : ℕ) :
    0 ≤ setupCost σ C L q e R :=
  mul_nonneg (h.tax_nonneg R) (by positivity)

/-- Template leading with the pure power. -/
public lemma Axis.template (h : A.Axis z e q C L) (R : ℕ) :
    A.Jet (R+q) (setupCost σ C L q e R) (weights z e) (R*e)
      (monomial (single z (R*e)) 1) := by
  have hd := (wt_axis z e (R*e)).le
  simpa [setupCost] using template_aux h R (R+1) hd (Nat.le_add_left ..)

end

end SAV.MX.RI.Alphabet
