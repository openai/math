module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slope
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Extract rebate from height. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections Profile

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {h : ℝ → Profile K → ℝ≥0∞} {E : (TimeGroup K → ℝ) → ℝ≥0∞}
  {f g : Profile K} {w x : ℝ}

private def rent (w : ℝ) (f : Profile K) := (w - f.mass) * f.moment

lemma rebate_nonneg : 0 ≤ rebate f g :=
  add_nonneg (mul_nonneg f.mass_nonneg g.moment_nonneg) (mul_nonneg g.mass_nonneg f.moment_nonneg)

private lemma rent_nonneg (hf : f.mass < w) : 0 ≤ rent w f :=
  mul_nonneg (sub_nonneg.mpr hf.le) f.moment_nonneg

private lemma rent_add (f g : Profile K) (w : ℝ) :
    rent w f + rent w g =
      rent w (f ⊔ g) + rent w (f ⊓ g) + rebate (f - g) (g - f) := by
  let u := f - g
  let v := g - f
  let b := f ⊓ g
  have hb : v + b = g := by rw [show b = g ⊓ f from inf_comm ..]; exact sub_add_inf ..
  change _ = _ + rent w b + rebate u v
  rw [show f ⊔ g = u + g from (sub_add_eq_sup ..).symm, ← hb,
    show f = u + b from (sub_add_inf ..).symm]
  simp only [rent, rebate, mass_add, moment_add]
  ring

lemma allow_height (hc : HasAffineHeight h E) (hw : (f ⊔ g).mass < w)
    (hx : h w (f ⊔ g) + h w (f ⊓ g) + ENNReal.ofReal x ≤ h w f + h w g) :
    Allow E f g x := by
  have hf := (mass_le_mass le_sup_left).trans_lt hw
  have hg := (mass_le_mass le_sup_right).trans_lt hw
  have hi := (mass_le_mass (inf_le_sup (a := f) (b := g))).trans_lt hw
  let a := fun z : Profile K => ENNReal.ofReal (rent w z)
  have c (z : Profile K) (hz : z.mass < w) : h w z = a z + E z.signal := hc z w hz
  rw [c _ hw, c _ hi, c _ hf, c _ hg, add_add_add_comm, add_assoc,
    add_add_add_comm (a f)] at hx
  have add : a f + a g = a (f ⊔ g) + a (f ⊓ g) + ENNReal.ofReal (rebate (f - g) (g - f)) := by
    unfold a
    rw [← ENNReal.ofReal_add (rent_nonneg hf) (rent_nonneg hg),
      ← ENNReal.ofReal_add (rent_nonneg hw) (rent_nonneg hi),
      ← ENNReal.ofReal_add (add_nonneg (rent_nonneg hw) (rent_nonneg hi)) rebate_nonneg,
      rent_add]
  rw [add, add_right_comm _ (ENNReal.ofReal (rebate ..)), add_assoc _ (_ + E g.signal)] at hx
  exact (ENNReal.add_le_add_iff_left (by simp [a])).mp hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
