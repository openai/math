module
public import OAI.NumberTheory.ShaAV.Seed.Volume.Setup
import OAI.NumberTheory.ShaAV.Seed.SecHeight
import OAI.NumberTheory.ShaAV.Seed.Volume.Arith
import OAI.NumberTheory.ShaAV.Seed.Ram.Orbit

/-!
# Cost of an intersection point

We have small sections whose restrictions span the functions on the
intersection. In particular, the discriminant estimate of `Ram.Orbit`
is applicable.
-/

namespace SAV.Volume.Data

open Module Real OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits

private lemma span_subset {X : Type*} {S T : Set X} (h : S ⊆ T) {B : Set (X → ℂ)}
    (hT : Submodule.span ℂ ((fun f (x : T) => f x.val) '' B) = ⊤) :
    Submodule.span ℂ ((fun f (x : S) => f x.val) '' B) = ⊤ := by
  let φ : (T → ℂ) →ₗ[ℂ] (S → ℂ) :=
    ⟨⟨fun f => f ∘ Set.inclusion h, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change Submodule.span ℂ ((φ ∘ fun f (x : T) => f x.val) '' B) = ⊤
  rw [Set.image_comp, ← Submodule.map_span, hT]
  exact top_unique fun g _ => ⟨Function.extend (Set.inclusion h) g 0, trivial,
    funext fun x => (Set.inclusion_injective h).extend_apply _ _ _⟩

variable [NNData] {X : AV} [X.Standard] (s : Data X) {x : X}

private lemma field_rank [CI.Theory] (hx : x ∈ zeros s.f)
    [NumberField (s.A.field s.K x)] :
    log (finrank ℚ (s.A.field s.K x)) ≤
      s.U * (1 + log s.d) + log (finrank ℚ s.K) := by
  have hk : 0 < (finrank ℚ s.K : ℝ) := Nat.cast_pos.mpr finrank_pos
  apply le_trans _ (add_le_add_left s.log_D _)
  rw [← log_mul s.D_pos.ne' hk.ne']
  apply log_le_log (Nat.cast_pos.mpr finrank_pos)
  rw [(s.smooth hx).finrank_field s.le, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ hk.le
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (s.orbit hx) s.finite)).trans ?_
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans s.card_le

variable [MetricKit] [X.Algebraic]

private lemma field_rd (hx : x ∈ zeros s.f) [NumberField (s.A.field s.K x)] :
    rdLog (s.A.field s.K x) ≤
      2 * (s.r * s.H + s.r * (s.d * X.height x) +
        (adelicCost s.K + 1) + log (finrank ℚ (s.A.field s.K x))) := by
  have hx' := s.rat hx
  have h := s.A.orbit_discr_eval s.le (s.smooth hx) s.B
    (span_subset (s.orbit hx) s.interp)
    (fun _ hf _ hg => s.cov hf _ hg x)
    ((WFinite.winf (s.r * s.H)).sub (X.wFinite_log_meter s.n (s.l * s.r) hx'))
    (fun _ hf w => X.fee_le_exp_iff.mp (AV.SmallSec.bound hf w x))
  rw [asum_sub, asum_winf, X.asum_log_meter _ _ hx', sub_neg_eq_add,
    ← mul_assoc (s.n ^ 2), Nat.cast_mul, mul_comm _ (s.r : ℝ), mul_assoc] at h
  exact h

public lemma cost [CI.Theory] (hx : x ∈ zeros s.f)
    [NumberField (s.A.field s.K x)] :
    adelicCost (s.A.field s.K x) ≤
      1000 * s.U^2 * (adelicCost s.K + s.H + s.d * X.height x + (log s.d)^2) := by
  rw [adelicCost]
  refine (add_le_add_right (s.field_rd hx) _).trans ?_
  apply cost_arith s.one_le s.hH s.hr
    (mul_nonneg (Nat.cast_nonneg _) (X.height_nonneg (s.rat hx))) _ _ (s.field_rank hx)
  · exact log_nonneg (by exact_mod_cast (finrank_pos (R := ℚ) (M := s.A.field s.K x)))
  · exact le_add_of_nonneg_right (rdLog_nonneg _)

end SAV.Volume.Data
