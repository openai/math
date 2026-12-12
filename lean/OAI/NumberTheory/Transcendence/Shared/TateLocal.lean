module

public import OAI.NumberTheory.Transcendence.Shared.TatePrincipal
public import Mathlib.RingTheory.Henselian
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A local ring in the Tate algebra

The subring of elements congruent modulo norm < 1 to a constant of
norm ≤ 1 is henselian local. Also, over algebraically closed base, units
of the Tate algebra are ℓ-divisible for |ℓ| = 1.
-/

@[expose] public section

open IsLocalRing

namespace OAI.NumberTheory.Transcendence

open Polynomial

lemma henselian_of_bounded {R : Type*} [NormedCommRing R] [CompleteSpace R]
    [IsLocalRing R] (h : ∀ x : R, ‖x‖ ≤ 1) (hm : ∀ x ∈ maximalIdeal R, ‖x‖ < 1) :
    HenselianLocalRing R := by
  constructor
  intro f _ a ha hd
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hd
  let r := f.eval a
  obtain ⟨g,hg⟩ := (f.map C).exists_mul_sq_add_linear_part_eq_eval_add (C a) (C r * X)
  have comp (p q : R[X]) : (p.map C).eval q = p.comp q := eval_map _ _
  rw [derivative_map, comp, comp, comp] at hg
  let p := C (-u) * g * X^2
  let F (x : R) := r * p.eval x - u
  have c : ContractingWith ‖r‖₊ F := by
    refine ⟨hm r ha, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    obtain ⟨z,hz⟩ := p.sub_dvd_eval_sub x y
    unfold F
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, ← mul_sub, hz]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (h z))) (norm_nonneg _))
  obtain ⟨x,hx,_⟩ := c.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨a+r*x, ?_, by simpa using (maximalIdeal R).mul_mem_right x ha⟩
  apply_fun eval x at hg
  simp only [eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X] at hg
  simp only [Function.IsFixedPt, F, p, eval_mul, eval_C, eval_pow, eval_X] at hx
  change f.eval _ = 0
  rw [← hg]
  linear_combination - r * (derivative f).eval a * hx - (r + (r*x)^2 * g.eval x) * hu

end OAI.NumberTheory.Transcendence

namespace PowerSeries.Tate

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

local notation "ι" => algebraMap K (Tate K 1)

/-- Integral with constant reduction. -/
def localRing : Subring (Tate K 1) where
  carrier := {f | ‖f‖ ≤ 1 ∧ ∃ a : K, ‖a‖ ≤ 1 ∧ ‖f - ι a‖ < 1}
  zero_mem' := ⟨by simp, 0, by simp⟩
  one_mem' := ⟨by simp, 1, by simp⟩
  neg_mem' := by
    rintro f ⟨hf,a,ha,h⟩
    exact ⟨by simpa, -a, by simpa, by rwa [map_neg, ← neg_sub', norm_neg]⟩
  add_mem' := by
    rintro f g ⟨hf,a,ha,h⟩ ⟨hg,b,hb,k⟩
    exact ⟨(norm_add_le_max ..).trans (max_le hf hg), a+b,
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb), by
        rw [map_add, add_sub_add_comm]
        exact (norm_add_le_max ..).trans_lt (max_lt h k)⟩
  mul_mem' := by
    rintro f g ⟨hf,a,ha,h⟩ ⟨hg,b,hb,k⟩
    refine ⟨by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hf, a*b,
      by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha, ?_⟩
    rw [map_mul, show f*g - ι a * ι b = (f - ι a)*g + (g - ι b)*ι a by ring]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans_lt h
    · rw [norm_mul, norm_algebraMap']
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt k

variable {K}

lemma mem_localRing {f : Tate K 1} {a : K} (ha : ‖a‖ ≤ 1) (h : ‖f - ι a‖ < 1) :
    f ∈ localRing K :=
  ⟨by
    rw [← sub_add_cancel f (ι a)]
    exact (norm_add_le_max ..).trans (max_le h.le (by simpa)), a, ha, h⟩

lemma small_mem {f : Tate K 1} (h : ‖f‖ < 1) : f ∈ localRing K :=
  mem_localRing (a := 0) (by simp) (by simpa)

lemma const_mem {a : K} (ha : ‖a‖ ≤ 1) : ι a ∈ localRing K :=
  mem_localRing ha (by simp)

lemma local_bound (x : localRing K) : ‖x‖ ≤ 1 := x.property.1

variable [CompleteSpace K]

instance : CompleteSpace (localRing K) :=
  @IsClosed.completeSpace_coe _ _ _ _ ((localRing K).toAddSubgroup.isClosed_of_isOpen (by
    refine Metric.isOpen_iff.mpr fun f hf => ⟨1, one_pos, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    rw [← sub_add_cancel g f]
    exact (localRing K).add_mem (small_mem hg) hf))

omit [CompleteSpace K] in
lemma normalize_diff {f : Tate K 1} {a : K} (h : ‖f - ι a‖ < ‖a‖) :
    ‖f * ι a⁻¹ - 1‖ < 1 := by
  have pos := (norm_nonneg _).trans_lt h
  rw [← map_one ι, ← mul_inv_cancel₀ (norm_pos_iff.mp pos), map_mul,
    ← sub_mul, norm_mul, norm_algebraMap', norm_inv, ← div_eq_mul_inv]
  exact (div_lt_one pos).mpr h

lemma local_nonunit (x : localRing K) : ¬ IsUnit x ↔ ‖x‖ < 1 := by
  constructor
  · contrapose!
    intro hx
    obtain ⟨a,ha,h⟩ := x.property.2
    have an : ‖a‖ = 1 := by
      by_contra ne
      exact hx.not_gt (show ‖x.val‖ < 1 by
        rw [← sub_add_cancel x.val (ι a)]
        exact (norm_add_le_max ..).trans_lt (max_lt h (by simpa using ha.lt_of_ne ne)))
    let y : localRing K := ⟨ι a⁻¹, const_mem (by simp [an])⟩
    have lt : ‖1 - x*y‖ < 1 := by
      rw [norm_sub_rev]
      exact normalize_diff (an.symm ▸ h)
    have := isUnit_one_sub_of_norm_lt_one lt
    rw [sub_sub_cancel, IsUnit.mul_iff] at this
    exact this.1
  · intro hx u
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp u
    have := (norm_mul_le x y).trans (mul_le_of_le_one_right (norm_nonneg _) (local_bound y))
    rw [hy, norm_one] at this
    exact hx.not_ge this

instance : IsLocalRing (localRing K) :=
  .of_nonunits_add fun a b ha hb => (local_nonunit _).mpr <|
    (norm_add_le_max a.val b.val).trans_lt (max_lt
      ((local_nonunit _).mp ha) ((local_nonunit _).mp hb))

lemma local_maximal (x : localRing K) : x ∈ maximalIdeal (localRing K) ↔ ‖x‖ < 1 :=
  local_nonunit x

instance : HenselianLocalRing (localRing K) :=
  OAI.NumberTheory.Transcendence.henselian_of_bounded local_bound (fun x => (local_maximal x).mp)

lemma unit_divisible (ℓ : ℕ) (n : ‖(ℓ : K)‖ = 1) (roots : ∀ a : K, ∃ b, b^ℓ = a)
    {f : Tate K 1} (hf : IsUnit f) : ∃ g, g^ℓ = f := by
  obtain ⟨a,ha⟩ := unit_approx hf
  have h := normalize_diff ha
  let x : localRing K := ⟨f * ι a⁻¹, mem_localRing (a := 1) (by simp) (by rwa [map_one])⟩
  have unit : IsUnit (ℓ : localRing K) := by
    by_contra no
    have this := (local_nonunit _).mp no
    change ‖(ℓ : localRing K).val‖ < 1 at this
    rw [Subring.coe_natCast] at this
    rw [← map_natCast ι, norm_algebraMap', n] at this
    exact lt_irrefl _ this
  have ne : ℓ ≠ 0 := by rintro rfl; simp at n
  obtain ⟨y,hy,_⟩ := HenselianLocalRing.is_henselian _
    (Polynomial.monic_X_pow_sub_C x ne) 1 (by
      simp
      rw [local_nonunit, norm_sub_rev]
      exact h) (by simpa [Polynomial.derivative_X_pow])
  have eq : y^ℓ = x := by simpa [Polynomial.IsRoot, sub_eq_zero] using hy
  have eq' : y.val^ℓ = f * ι a⁻¹ := congrArg Subtype.val eq
  obtain ⟨b,hb⟩ := roots a
  refine ⟨y.val * ι b, ?_⟩
  have nz := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  rw [mul_pow, eq', ← map_pow, hb, mul_assoc, ← map_mul, inv_mul_cancel₀ nz, map_one, mul_one]

end PowerSeries.Tate

namespace PowerSeries.Tate

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    {σ : K →+* K} (hs : ∀ a, ‖σ a‖ = ‖a‖)

local notation "ι" => algebraMap K (Tate K 1)

noncomputable def twist (hs : ∀ a, ‖σ a‖ = ‖a‖) : Tate K 1 →+* Tate K 1 where
  toFun f := ⟨map σ (forget f), by
    change PowerSeries.IsRestricted 1 (map σ (forget f))
    rw [PowerSeries.isRestricted_iff']
    have h := (PowerSeries.isRestricted_iff' 1 _).mp f.restricted
    simpa only [PowerSeries.coeff_map, hs] using h⟩
  map_one' := forget_injective (map_one (map σ))
  map_mul' f g := forget_injective (map_mul (map σ) (forget f) (forget g))
  map_zero' := forget_injective (map_zero (map σ))
  map_add' f g := forget_injective (map_add (map σ) (forget f) (forget g))

lemma forget_twist (f : Tate K 1) : forget (twist hs f) = map σ (forget f) := rfl

lemma norm_twist (f : Tate K 1) : ‖twist hs f‖ = ‖f‖ := by
  simp [norm_eq, forget_twist, hs]

lemma twist_const (a : K) : twist hs (ι a) = ι (σ a) :=
  forget_injective (by simp [forget_twist])

lemma twist_var : twist hs var = var :=
  forget_injective (by simp [forget_twist])

lemma twist_local {f : Tate K 1} (h : f ∈ localRing K) : twist hs f ∈ localRing K := by
  obtain ⟨a,ha,h⟩ := h.2
  exact mem_localRing (a := σ a) (by rwa [hs]) (by rwa [← twist_const hs, ← map_sub, norm_twist])

lemma twist_eval {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A]
    (τ : A →+* A) (n : ∀ a, ‖τ a‖ = ‖a‖)
    (comm : ∀ a, τ (algebraMap K A a) = algebraMap K A (σ a))
    {x : A} (hx : ‖x‖ ≤ 1) (fixed : τ x = x) (f : Tate K 1) :
    eval hx (twist hs f) = τ (eval hx f) := by
  induction f using induction with
  | closed =>
    have c₁ := (AddMonoidHomClass.isometry_of_norm τ n).continuous
    have c₂ := (AddMonoidHomClass.isometry_of_norm _ (norm_twist hs)).continuous
    exact isClosed_eq ((continuous_eval _).comp c₂) (c₁.comp (continuous_eval _))
  | power => simp [Algebra.smul_def, twist_const, twist_var, comm, fixed]
  | add _ _ e d => rw [map_add, map_add, map_add, map_add, e, d]

end PowerSeries.Tate
