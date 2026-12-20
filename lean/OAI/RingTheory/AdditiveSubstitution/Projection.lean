module

public import OAI.RingTheory.AdditiveSubstitution.Integral
public import OAI.RingTheory.Frobenius.MonomialBound

/-!
# Semilinear projections on bounded series

Over a field with a finite orthogonal p-basis, the substitution on bounded series
admits a norm-nonincreasing semilinear projection. We use it to describe the closed
unit ball in the preimage of the Tate subring.
-/

open OAI.RingTheory.Frobenius

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution
namespace Integral

open OAI.Analysis.Nonarchimedean BoundedSeries

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
  [Fact p.Prime] [CharP K p] (A : Integral p K)
variable {ι : Type*} [Finite ι] {x : ι → K}

/-- A semilinear retraction of the twisted substitution on bounded series. It
preserves constants as a set and contracts norms after raising them to the
Frobenius power of the substitution. -/
structure IsProjection (π : BoundedSeries K →+ BoundedSeries K) : Prop where
  one : π 1 = 1
  mul : ∀ f g, π (A.twistedMap f * g) = f * π g
  constant : ∀ a, ∃ b, π (C a) = C b
  norm_le : ∀ f, ‖π f‖ ^ p ^ A.twist ≤ ‖f‖

omit [IsUltrametricDist K] in
theorem exists_scalar_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (n : ℕ) :
    ∃ P : K →+ K, P 1 = 1 ∧
        (∀ a b, P (a ^ p ^ n * b) = a * P b) ∧ (∀ a, ‖P a‖ ^ p ^ n ≤ ‖a‖) := by
  classical
  induction n with
  | zero => exact ⟨.id _, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨P, h1, hm, hn⟩ := ih
    let Q : K →+ K :=
      { toFun := fun a => P (hx.coeff a 0)
        map_zero' := by simp
        map_add' := by simp [hx.coeff_add] }
    refine ⟨Q, ?_, fun a b => ?_, fun a => ?_⟩
    · change P _ = _
      rw [hx.coeff_one, Pi.single_eq_same, h1]
    · change P _ = _
      rw [pow_succ, pow_mul, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, hm]
      rfl
    · rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) (hn (hx.coeff a 0)) _).trans ?_
      simpa [pMonomial_zero] using hb.coeff_bound hx a 0

theorem exists_projection (hx : IsPBasis p x) (hb : PMonomialBound p x 1) :
    ∃ π, A.IsProjection π := by
  obtain ⟨P, h1, hm, hn⟩ := exists_scalar_projection hx hb A.twist
  let U := (A.toAdditiveSubstitution.projection P).comp toPowerSeries.toAddMonoidHom
  have hc (f : BoundedSeries K) (n) : ‖PowerSeries.coeff n (U f)‖ ^ p ^ A.twist ≤ ‖f‖ := by
    have he : toPowerSeries (reparam (compInverse (ofPolynomial A.cover)) f) =
        PowerSeries.reparam (PowerSeries.compInverse A.cover) (toPowerSeries f) := by
      rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
          toPowerSeries_compInverse A.isReversible, toPowerSeries_ofPolynomial]
    change ‖PowerSeries.coeff _ (A.toAdditiveSubstitution.projection P (toPowerSeries f))‖ ^ _ ≤ _
    rw [AdditiveSubstitution.projection_apply, AdditiveSubstitution.coeff_coeffProjection, ← he,
    coeff_toPowerSeries]
    exact (hn _).trans ((norm_coeff_le ..).trans ((reparam _).norm_le _))
  let π : BoundedSeries K →+ BoundedSeries K := {
    toFun := fun f => ofPowerSeries (U f) ⟨max 1 ‖f‖, fun n =>
      le_of_pow_le_pow_left₀ A.q_ne_zero (by positivity)
        ((hc f n).trans ((le_max_right _ _).trans
          (le_self_pow₀ (le_max_left _ _) A.q_ne_zero)))⟩
    map_zero' := by apply toPowerSeries_injective; simp
    map_add' := by intro _ _; apply toPowerSeries_injective; simp
  }
  have hπ (f) : toPowerSeries (π f) = A.toAdditiveSubstitution.projection P (toPowerSeries f) := rfl
  refine ⟨π, ?_, fun f g => ?_, fun a => ⟨P a, ?_⟩, fun f => ?_⟩
  · apply toPowerSeries_injective
    rw [hπ, map_one, A.toAdditiveSubstitution.projection_one h1]
  · apply toPowerSeries_injective
    rw [hπ, map_mul, toPowerSeries_twistedMap, map_mul toPowerSeries, hπ]
    exact A.toAdditiveSubstitution.projection_twistedMap_mul hm _ _
  · apply toPowerSeries_injective
    rw [hπ, toPowerSeries_C, toPowerSeries_C, AdditiveSubstitution.projection_C]
  · rw [← norm_mapFrobenius]
    apply norm_le_iff.mpr
    intro n
    rw [coeff_mapFrobenius, norm_pow]
    exact hc f n

namespace IsProjection

variable {A} {π : BoundedSeries K →+ BoundedSeries K} (h : A.IsProjection π)
include h

theorem norm_le_one {f : BoundedSeries K} (hf : ‖f‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  le_of_pow_le_pow_left₀ A.q_ne_zero zero_le_one (by
    rw [one_pow]; exact (h.norm_le f).trans hf)

theorem twistedMap (f : BoundedSeries K) : π (A.twistedMap f) = f := by
  simpa only [h.one, mul_one] using h.mul f 1

theorem continuous : Continuous π := by
  rw [Metric.continuous_iff]
  refine fun b ε hε => ⟨_, pow_pos hε (p ^ A.twist), fun a ha => ?_⟩
  rw [dist_eq_norm_sub] at ha ⊢
  rw [← map_sub]
  exact lt_of_not_ge fun hh =>
    ha.not_ge ((pow_le_pow_left₀ hε.le hh _).trans (h.norm_le _))

theorem mem_polynomialSubring {f : BoundedSeries K} (hf : IsPolynomial f) : π f ∈ A.polynomialSubring := by
  obtain ⟨S,hX,hC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul ⊤ (fun _ => trivial) (by trivial) A.polynomialSubring
    (fun a _ => by
      obtain ⟨b,hb⟩ := h.constant a
      change π (C a) ∈ A.polynomialSubring
      rw [hb]
      exact A.C_mem_polynomialSubring _)
    A.X_mem_polynomialSubring A.coordinate_mem_polynomialSubring
  exact hS _ (BoundedSeries.polynomialSubring_le (fun a => hC a (by trivial)) hX hf)

theorem mem_of_ball_polynomialSubring (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f : BoundedSeries K} (hf : IsPolynomial f) (hn : ‖f‖ ≤ 1) : π f ∈ T := by
  have hc a (ha : ‖a‖ ≤ 1) : π (C a) ∈ T := by
    have hb := h.norm_le_one (f := C a) (by rwa [norm_C])
    obtain ⟨b,he⟩ := h.constant a
    rw [he]
    exact hC _ (by rwa [he, norm_C] at hb)
  have hi : ‖(A.cover.coeff 1)⁻¹‖ ≤ 1 := by rw [norm_inv, A.linear_unit, inv_one]
  obtain ⟨S,sX,sC,hS⟩ := A.toAdditiveSubstitution.exists_project_mem C.toRingHom X A.coordinate A.twistedMap π
    A.twistedMap_X_eval₂ A.twistedMap_coordinate h.mul (UnitBall.subring K)
    A.norm_coeff_le_one hi T hc hX hy
  apply hS
  obtain ⟨g,rfl⟩ := hf
  rw [ofPolynomial_eq_aeval]
  change g.eval₂ C.toRingHom X ∈ S
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => S.mul_mem (sC _ ?_) (S.pow_mem sX _)
  exact coeff_ofPolynomial i g ▸ (norm_coeff_le ..).trans hn

theorem mem_closure_polynomialSubring {f : BoundedSeries K} (hf : IsTate f) :
    π f ∈ closure (A.polynomialSubring : Set (BoundedSeries K)) :=
  Set.MapsTo.closure (fun _ => h.mem_polynomialSubring) h.continuous (isTate_iff_closure.mp hf)

theorem mem_tateSubring {f : BoundedSeries K} (hf : IsTate f) : π f ∈ A.tateSubring :=
  closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring (h.mem_closure_polynomialSubring hf)

end IsProjection

variable (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
include hx hb

theorem tateSubring_eq_closure :
    (A.tateSubring : Set (BoundedSeries K)) = closure (A.polynomialSubring : Set (BoundedSeries K)) := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  refine Set.Subset.antisymm ?_ (closure_minimal A.polynomialSubring_le_tateSubring A.isClosed_tateSubring)
  intro f hf
  rw [← h.twistedMap f]
  exact h.mem_closure_polynomialSubring hf

theorem tateSubring_le {S : Subring (BoundedSeries K)}
    (hS : IsClosed (S : Set (BoundedSeries K)))
    (hC : ∀ a, C a ∈ S) (hX : X ∈ S) (hy : A.coordinate ∈ S) :
    A.tateSubring ≤ S := by
  change (A.tateSubring : Set (BoundedSeries K)) ⊆ S
  rw [A.tateSubring_eq_closure hx hb]
  exact closure_minimal (A.polynomialSubring_le hC hX hy) hS

theorem ball_polynomialSubring_le (T : Subring (BoundedSeries K))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.polynomialSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  obtain ⟨π, h⟩ := A.exists_projection hx hb
  rw [← h.twistedMap f]
  exact h.mem_of_ball_polynomialSubring T hX hC hy hf (A.norm_twistedMap_le_one hn)

theorem ball_tateSubring_le (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T) (hy : A.coordinate ∈ T)
    {f} (hf : f ∈ A.tateSubring) (hn : ‖f‖ ≤ 1) : f ∈ T := by
  have ho : IsOpen {g : BoundedSeries K | ‖g‖ ≤ 1} := by
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : BoundedSeries K) one_ne_zero
  change f ∈ (A.tateSubring : Set (BoundedSeries K)) at hf
  rw [A.tateSubring_eq_closure hx hb] at hf
  exact closure_minimal (fun _ h => A.ball_polynomialSubring_le hx hb T hX hC hy h.2 h.1) hT
    (ho.inter_closure ⟨hn,hf⟩)

/-- The closed unit ball in substitution Tate series is topologically generated by
integral constants, the variable and p-th powers. -/
theorem ball_induction (T : Subring (BoundedSeries K)) (hT : IsClosed (T : Set (BoundedSeries K)))
    (hX : X ∈ T) (hC : ∀ a, ‖a‖ ≤ 1 → C a ∈ T)
    (hp : ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ^ p ∈ T) :
    ∀ f ∈ A.tateSubring, ‖f‖ ≤ 1 → f ∈ T :=
  fun _ => A.ball_tateSubring_le hx hb T hT hX hC
    (A.coordinate_p_induction T hX hC (hp _ A.coordinate_mem_tateSubring A.norm_coordinate_le))

end Integral

end OAI.RingTheory.AdditiveSubstitution
