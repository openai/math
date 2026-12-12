module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy

/-! # Weighted magnitudes

Local magnitude estimates, notably functoriality up to a
factor constant in time for filtered maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [NormedField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

open Real

variable (A : Tests K L V) (t : ℝ)

private lemma finite_mag (x : V) :
    Set.Finite (insert 0 (Set.range fun j => exp (A.wt j * t) * ‖A.row j x‖)) :=
  (Set.finite_range _).insert _

lemma mag_nonneg (x : V) : 0 ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert _ _)

lemma le_mag (j : A.ι) (x : V) :
    exp (A.wt j * t) * ‖A.row j x‖ ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j))

lemma norm_le (j : A.ι) (x : V) :
    ‖A.row j x‖ ≤ exp (-(A.wt j * t)) * A.mag t x := by
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact A.le_mag _ _ _

variable {A t}

lemma mag_le {x : V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b) : A.mag t x ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hb
  · exact h j


lemma mag_le_iff {x : V} {b : ℝ} (hb : 0 ≤ b) :
    A.mag t x ≤ b ↔ ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b :=
  ⟨fun h j => (A.le_mag t j x).trans h, mag_le hb⟩

lemma mag_le_exp {x : V} {u : ℝ} :
    A.mag t x ≤ exp u ↔ ∀ j, ‖A.row j x‖ ≤ exp (u - A.wt j * t) := by
  simp only [mag_le_iff (exp_pos u).le, exp_sub, le_div_iff₀' (exp_pos _)]

lemma mag_le_rpow {x : V} {H s : ℝ} (hH : 0 < H) :
    A.mag (log H) x ≤ H ^ s ↔ ∀ j, ‖A.row j x‖ ≤ H ^ (s - A.wt j) := by
  simp only [rpow_def_of_pos hH, mag_le_exp, sub_mul, mul_comm (log H)]

variable (A t)

lemma mag_zero : A.mag t 0 = 0 :=
  le_antisymm (mag_le le_rfl (by simp)) (mag_nonneg ..)

lemma mag_iSup (x : V) :
    A.mag t x = ⨆ j, exp (A.wt j * t) * ‖A.row j x‖ := by
  apply le_antisymm
  · exact mag_le (Real.iSup_nonneg (fun _ => by positivity)) (le_ciSup ((Set.finite_range _).bddAbove))
  · exact Real.iSup_le (fun j => A.le_mag _ j _) (mag_nonneg ..)

lemma mag_smul (c : K) (x : V) :
    A.mag t (c • x) = ‖algebraMap K L c‖ * A.mag t x := by
  rw [mag_iSup, mag_iSup, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [map_smul, Algebra.smul_def, norm_mul, mul_left_comm ‖_‖]

lemma mag_add_le (x y : V) : A.mag t (x+y) ≤ A.mag t x + A.mag t y := by
  refine mag_le (add_nonneg (mag_nonneg ..) (mag_nonneg ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (A.le_mag ..) (A.le_mag ..)

lemma mag_nonarch (h : IsNonarchimedean (norm : L → ℝ)) :
    IsNonarchimedean (A.mag t) := by
  intro x y
  refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (h ..) (exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max (A.le_mag ..) (A.le_mag ..)

lemma mag_comp (f : W →ₗ[K] V) (x : W) :
    (A.comp f).mag t x = A.mag t (f x) := rfl

lemma mag_restrict (U : Submodule K V) (x : U) :
    (A.restrict U).mag t x = A.mag t x := rfl

lemma mag_sub [Finite J] (r : J → A.ι) (x : V) :
    (A.sub r).mag t x ≤ A.mag t x :=
  mag_le (mag_nonneg ..) fun j => A.le_mag t (r j) x

lemma mag_append (B : Tests K L V) (x : V) :
    (A.append B).mag t x = max (A.mag t x) (B.mag t x) := by
  apply le_antisymm
  · refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) ?_
    rintro (i|i)
    · exact (A.le_mag t i x).trans (le_max_left ..)
    · exact (B.le_mag t i x).trans (le_max_right ..)
  · exact max_le
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inl i) x)
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inr i) x)

lemma mag_coords (L : Type) [NormedField L] [Algebra K L] [Finite d] (x : d → K) :
    (coords K L d).mag t x = ⨆ i, ‖algebraMap K L (x i)‖ := by
  rw [mag_iSup]
  change (⨆ i, exp (0 * t) * ‖algebraMap K L (x i)‖) = _
  simp

lemma mag_ofMatrix [Finite J] [Fintype d] (M : Matrix J d L) (w : J → ℝ) (x : d → K) :
    (ofMatrix K M w).mag t x =
      ⨆ j, exp (w j * t) * ‖M.mulVec (fun i => algebraMap K L (x i)) j‖ := by
  rw [mag_iSup]
  simp_rw [ofMatrix_apply]
  rfl

/-! ## Comparison -/

/-- Time change. -/
lemma mag_change (t' c : ℝ) (h : ∀ j, A.wt j * (t - t') ≤ c) (x : V) :
    A.mag t x ≤ exp c * A.mag t' x := by
  refine mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_
  have hj := h j
  rw [mul_sub, sub_le_iff_le_add] at hj
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (norm_nonneg _)).trans ?_
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_mag ..) (exp_pos _).le

lemma mag_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (x : V),
    A.mag u x ≤ exp (C * |u - v|) * A.mag v x := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => |A.wt j|).bddAbove
  refine ⟨max C 0, le_max_right .., fun u v => A.mag_change _ _ _ fun j => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨j,rfl⟩).trans (le_max_left ..)) (abs_nonneg _)

variable {A}

/-- Weighted bound for arbitrary linear forms in the flag. -/
lemma bound_flag {s : ℝ} {ℓ} (h : ℓ ∈ A.flag s) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, exp (s * t) * ‖ℓ x‖ ≤ C * A.mag t x := by
  induction h using Submodule.span_induction with
  | mem ℓ hm =>
    obtain ⟨j,hj,rfl⟩ := hm
    refine ⟨1, fun t ht x => ?_⟩
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht)) (norm_nonneg _)) (A.le_mag ..)
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ik
    refine ⟨C+D, fun t ht x => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ ht _) (hD _ ht _)
  | smul a _ _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖a‖ * C, fun t ht x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ ht _) (norm_nonneg _)

private lemma le_exp (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

/-- Filtered maps are bounded uniformly in positive time. -/
lemma Pulls.mag_bound {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, B.mag t (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => bound_flag (h j)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun t ht x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..))
    fun j => (hc j t ht x).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨j,rfl⟩).trans (le_exp C)) (mag_nonneg ..))⟩

variable {t}

lemma Spans.bound (h : A.Spans) (t : ℝ) (ℓ : V →ₗ[K] L) :
    ∃ C : ℝ, ∀ x, ‖ℓ x‖ ≤ exp C * A.mag t x := by
  obtain ⟨s,hs⟩ := (Set.finite_range A.wt).bddBelow
  have hm : ℓ ∈ A.flag s := by rw [h.flag_eq_top (fun i => hs ⟨i,rfl⟩)]; trivial
  obtain ⟨C,hC⟩ := bound_flag hm
  specialize hC 0 le_rfl
  simp only [mul_zero, exp_zero, one_mul] at hC
  obtain ⟨D,_,hD⟩ := A.mag_lip
  refine ⟨C + D * |0 - t|, fun x => (hC x).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul (le_exp C) (hD ..) (mag_nonneg ..) (exp_pos _).le

lemma Spans.mag_pos (h : A.Spans) (t : ℝ) {x : V} (hx : x ≠ 0) : 0 < A.mag t x := by
  refine lt_of_le_of_ne (mag_nonneg ..) fun he => hx ?_
  let b := Free.chooseBasis K V
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K L).comp (b.coord i))
  specialize hC x
  rw [← he, mul_zero, norm_le_zero_iff] at hC
  exact (map_eq_zero (algebraMap K L)).mp hC

lemma Spans.mag_bound (h : A.Spans) (B : Tests K L W) (f : V →ₗ[K] W) (t u : ℝ) :
    ∃ C : ℝ, ∀ x, B.mag u (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => h.bound t ((B.row j).comp f)
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => B.wt j * u + c j).bddAbove
  refine ⟨C, fun x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hc j x) (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hC ⟨j,rfl⟩)) (mag_nonneg ..)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
