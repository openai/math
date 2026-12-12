module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
public import Mathlib.Analysis.Normed.Field.WithAbs
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth

/-!
# The priced field of bounded families modulo null families

Following PadicSchanuel.LocalWeights.ValueGroupExtension, PadicSchanuel.LocalWeights.Ultralimit. Compared to
`ExtendThermal` we want more interface: full representation
of the analytic ultrapower, and the price limit property for
varying tensor entries. We use ℂ to realize the field.
-/

@[expose] public section
noncomputable section

open Filter Topology

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue PeriodBounds

/-- Coefficient field for the base C_p, as distinct from the
whole extended field in `DenseValueField.full`. -/
def LocalPriceExtension.box {p : ℕ} [Fact p.Prime] [HasFullValueGroup] (L : LocalPriceExtension p) : DenseValueField where
  K := L.ι.fieldRange
  round x y h := by
    obtain ⟨z,z1,z2⟩ :=
      Curves.DiskEstimates.lt_norm_lt ℂ_[p] (Real.exp_pos x).le (Real.exp_lt_exp.mpr h)
    refine ⟨L.ι z, ⟨_,rfl⟩, ?_⟩
    rw [L.norm]; exact ⟨z1.le,z2.le⟩

lemma LocalPriceExtension.mem_box {p : ℕ} [Fact p.Prime] [HasFullValueGroup] (L : LocalPriceExtension p) (z) : L.ι z ∈ L.box.K :=
  ⟨_,rfl⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Tensor OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

structure LocalUltralimit (p : ℕ) [Fact p.Prime] [HasFullValueGroup] {J : Type} (u : Ultrafilter J)
    extends OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltralimitPriceModel ℂ (fun _ => ℂ_[p]) u where
  ι : ℂ_[p] →+* ℂ
  const (z : ℂ_[p]) : R (ι z) (fun _ => z)
  of_bounded {x : J → ℂ_[p]} : (∃ r, ∀ᶠ j in u, ‖x j‖ ≤ r) → ∃ a, R a x
  complete : CompleteSpace (WithAbs (ν : AbsoluteValue ℂ ℝ))

namespace LocalUltralimit

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {J : Type} {u : Ultrafilter J}
  (D : LocalUltralimit p u) {a b : ℂ} {x y : J → ℂ_[p]}

lemma norm' (h : D.R a x) : Tendsto (fun j => ‖x j‖) u (𝓝 (ν a)) := D.norm h

lemma norm_const (z : ℂ_[p]) : ν (D.ι z) = ‖z‖ :=
  tendsto_nhds_unique (D.norm' (D.const z)) tendsto_const_nhds

lemma eq_iff (h : D.R a x) (g : D.R b y) :
    a = b ↔ Tendsto (fun j => ‖x j - y j‖) u (𝓝 0) := by
  have t := D.norm' (D.sub h g)
  constructor
  · rintro rfl
    rw [sub_self, map_zero] at t
    exact t
  · intro s
    simpa [sub_eq_zero] using tendsto_nhds_unique t s

lemma unique (h : D.R a x) (g : D.R b x) : a = b :=
  (D.eq_iff h g).mpr (by simp)

lemma null (h : Tendsto (fun j => ‖x j‖) u (𝓝 0)) : D.R 0 x := by
  obtain ⟨a,g⟩ := D.of_bounded h.isBoundedUnder_le
  have : a = 0 := by simpa using tendsto_nhds_unique (D.norm' g) h
  exact this ▸ g

lemma congr (h : D.R a x) (g : Tendsto (fun j => ‖x j - y j‖) u (𝓝 0)) :
    D.R a y := by
  simpa using D.sub h (D.null (x := x-y) g)

lemma bounded_iff : (∃ a, D.R a x) ↔ ∃ r, ∀ᶠ j in u, ‖x j‖ ≤ r :=
  ⟨by rintro ⟨_,h⟩; exact (D.norm' h).isBoundedUnder_le, D.of_bounded⟩

lemma total_bounded (a : ℂ) : ∃ x, D.R a x ∧ ∀ j, ‖x j‖ ≤ ν a + 1 := by
  obtain ⟨x,h⟩ := D.total a
  let y j := if ‖x j‖ ≤ ν a + 1 then x j else 0
  have g : ∀ᶠ j in u, x j = y j := by
    filter_upwards [(D.norm' h).eventually (ge_mem_nhds (lt_add_one (ν a)))] with j hj
    exact (ite_eq_left hj).symm
  refine ⟨y,D.congr h (tendsto_const_nhds.congr' ?_), ?_⟩
  · exact g.mono fun _ hj => by simp [hj]
  · intro j
    unfold y
    split
    · assumption
    · exact (norm_zero).trans_le (add_nonneg (ν.nonneg _) zero_le_one)

variable {X : Type} [Finite X] [Nonempty X] {t : ℝ}

/-- The price lift we use for base C_p calculations. -/
def lift : LocalPriceExtension p where
  ι := D.ι
  norm := D.norm_const
  up P := D.price fun _ => P
  eq P _ _ _ L x := by
    have r : D.Vec (D.ι ∘ x) (fun _ => x) := fun _ => D.const _
    exact tendsto_nhds_unique (D.price_lim (fun _ => P) L r) tendsto_const_nhds
  congr P Q _ _ _ L M e := by
    funext x
    exact tendsto_nhds_unique_of_eventuallyEq
      (D.price_lim (fun _ => P) L (D.cast_vec x))
      (D.price_lim (fun _ => Q) M (D.cast_vec x)) (.of_forall fun _ => congrFun e _)

@[simp] lemma lift_ι : D.lift.ι = D.ι := rfl

lemma up_lim (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ_[p] t) (L : Layout Plane X)
    {a : X → ℂ} {x : J → X → ℂ_[p]} (h : ∀ i, D.R (a i) (fun j => x j i)) :
    Tendsto (fun j => P.ρ L (x j)) u (𝓝 ((D.lift.up P).ρ L a)) :=
  D.price_lim (fun _ => P) L h

end LocalUltralimit

class SamplingBound : Prop where
  deluge (p : ℕ) [Fact p.Prime] {J : Type} [Countable J] (u : Ultrafilter J)
    (hu : (u : Filter J) ≤ cofinite) : ∃ _ : HasFullValueGroup, Nonempty (LocalUltralimit p u)

end OAI.NumberTheory.Transcendence.PeriodBounds
