module

public import OAI.NumberTheory.Langlands.Transverse.Projects.ThroughLoom
public import OAI.NumberTheory.Langlands.Transverse.Simultaneous
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithLoom

/-!
# Perfect projections through arithmetic window profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open ArithmeticIntersections Arith

variable {R : Arith}

private theorem bundle_weight : Weighting (fun X : R.B => Bundle.rank X) :=
  Sized.weighting (L := len R.G) R.genT ⟨len_tUnit _, len_tObj⟩

attribute [local instance] Place.loom_bound

section
variable [SlopeTensor R]

/-- Min law for window profiles, for a perfect bundle projection. -/
theorem Projects.bundle_window {X W Y : R.B} {f : Mor (X ⊗ₒ W) Y}
    (hf : Projects (C := R.B) Bundle.rank f (Bundle.rank Y) 0)
    (hW : Bundle.rank W = 1) (v : Place R) (j : v.Eval) {a b} (hab : a < b)
    (U : Sb (v.red a b X)) (t : ℝ) :
    j.slope (((v.red a b).map f).push ((v.redTensor a b).cyl W U)).obj t =
      min (j.slope U.obj t) (Bundle.rank Y) := by
  obtain ⟨U, rfl⟩ := (v.shunt a b X).surjective U
  rw [← v.shunt_cyl, ← v.shunt_map, v.shunt_slope, v.shunt_slope]
  exact hf.window (v.loom_window _ (sub_pos.mpr hab)) bundle_weight
    (v.loom_profile _ (sub_pos.mpr hab) j) hW U t

end

namespace Simultaneous

open MeasureTheory

variable [Abel C] [Measured C] {A : Type} [MeasurableSpace A] {μ : Measure A} {X : C}
    (d : Simultaneous μ X)

/-- Assertion for all arithmetic windows, including after extension
(`F` could transport neutrals to a larger arithmetic setting). -/
def Windows : Prop :=
  ∀ {R : Arith} (F : TFun C R.B),
    (∀ Z, Bundle.rank (F Z) = len C Z) →
    ∀ s, MeasurableSet s →
    ∀ (v : Place R) (j : v.Eval) {a b}, a < b →
    ∀ (U : Sb (v.red a b (F X))) (t : ℝ),
      let f := (F.mul X d.W).hom ≫ₐ F.map (d.proj s)
      j.slope (((v.red a b).map f).push ((v.redTensor a b).cyl (F d.W) U)).obj t =
        min (j.slope U.obj t) (μ.real s * len C X)

variable [TensorMeasured C] [IsProbabilityMeasure μ]

theorem windows_of (hslope : ∀ S, SlopeTensor S) : d.Windows := by
  intro R F he s hs v j a b hab U t f
  have := hslope R
  let Y := (d.summand s) ⊗ₒ d.W
  have hw : Bundle.rank (F d.W) = 1 := (he _).trans d.battery
  have hlen : Bundle.rank (F Y) = len C (d.summand s) := by
    rw [he, len_tObj, d.battery, mul_one]

  have hf : Projects (C := R.B) Bundle.rank f (Bundle.rank (F Y)) 0 :=
    hlen.symm ▸ (d.works hs).extend F he
  rw [← d.summand_len hs, ← hlen]
  exact hf.bundle_window hw v j hab U t

end Simultaneous
end OAI.NumberTheory.Langlands.Transverse
