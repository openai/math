module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Bounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic

/-!
# Pulse tree drive band and chain parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open NumberField MT Chain
open Real hiding Angle

namespace Node

variable {W : Web} {K : GField} {p : Plan W K}
variable (t : Node p)

abbrev Runs (m : ℕ) := 1 ≤ m ∧ m ≤ t.k

abbrev band (m : ℕ) := drive t.J t.X m
abbrev top (m : ℕ) := driveTop t.s t.X m

def wind (m : ℕ) := weight t.X m * exp (m*Template.drift t.X)

/-- Estimates for any of the chain lengths in this node. -/
def Air (m : ℕ) : Prop :=
  t.wind m ∈ Set.Icc (m:ℝ) ((m:ℝ) + 1/(t.k:ℝ)) ∧
  exp (m*Template.drift t.X) ∈ Set.Icc 1 (1 + 1/(t.k:ℝ)) ∧
  boost t.X m t.H = t.H * t.wind m ∧
  exp (t.top m) = t.u * t.wind m ∧
  (t.band m).mass ∈ Set.Icc 0 (t.J.mass + (K.d:ℝ)/t.k) ∧
  (t.band m).cost ∈ Set.Icc 0 (m*t.J.cost + K.d*t.u/t.k)

namespace Valid

variable {t} (h : t.Valid) {m : ℕ}
include h

lemma runs : t.Runs t.k := ⟨by waterfall [h.deck], le_rfl⟩

lemma narrow (hm : t.Runs m) :
    1/4 + t.gap + 2*blur t.X m ≤ 1/2 := by
  waterfall [h.deck, hm] unfold [blur, Template.drift]

lemma band (hm : t.Runs m) :
    Clip p.S (t.band m) (t.top m) (1/4 + t.gap + 2*blur t.X m) p.M :=
  h.clip.drive_band h.large (h.narrow hm)

lemma air (hm : t.Runs m) : t.Air m := by
  have bd : exp (m*Template.drift t.X) ∈ Set.Icc 1 (1 + t.X⁻¹ ^ 4) := by
    have dr0 : 0 ≤ m*Template.drift t.X := by
      waterfall [h.deck, hm] unfold [Template.drift]
    have dr : m*Template.drift t.X < 1 := by
      waterfall [h.deck, hm] unfold [Template.drift]
    refine ⟨Real.one_le_exp dr0, (exp_bound_div_one_sub_of_interval dr0 dr).trans ?_⟩
    apply (div_le_iff₀ (sub_pos.mpr dr)).mpr
    waterfall [h.deck, hm] unfold [Template.drift]
  have top : exp (t.top m) = t.u * t.wind m := drive_exp h.large _ _
  have windOK : t.wind m ∈ Set.Icc (m:ℝ) ((m:ℝ) + 1/(t.k:ℝ)) := by
    waterfall [h.deck, hm, bd] unfold [wind, weight, ratio]
  refine ⟨windOK, ?_, mul_assoc .., top,
    ⟨(t.band m).mass_nonneg, (h.clip.drive_mass h.large).trans ?_⟩,
    ⟨(t.band m).cost_nonneg, (h.clip.drive_cost h.large).trans ?_⟩⟩
  · waterfall [h.deck, hm, bd]
  · waterfall [h.deck, hm] unfold [blur, Template.drift]
  · waterfall [h.deck, hm, windOK, top] unfold [weight, ratio, blur, Template.drift]

lemma crew (hm : t.Runs m) {w : ℝ} (hw : w ∈ Set.Icc 0 ((t.k:ℝ)^2)) :
    t.farm.Crew m (t.band m) w := by
  refine ⟨hm.1, ?_, hw.1, ?_, h.clip.drive_ladder h.large (h.narrow hm)⟩
  · waterfall [h.deck, hm]
  · waterfall [h.deck, hm, hw] unfold [castWidth]

lemma cost (hm : t.Runs m) :
    t.farm.cost m ≤ K.d*t.H / (t.k:ℝ)^4 := by
  waterfall [h.deck, hm, h.air hm] unfold [Farm.cost, castFee, chi]

lemma layer :
    layerLoss t.X W K t.H ≤ K.d*t.H / (t.k:ℝ)^4 := by
  waterfall [h.deck] unfold [layerLoss]

lemma tiny {G : ℝ} (hG : G ∈ Set.Icc 0 ((t.k:ℝ)^4*t.H))
    {n : ℕ} (hn : (n:ℝ) ≤ (t.k:ℝ)^2) :
    t.X⁻¹ ^ 100 * bill W K G n ≤ K.d*t.H / (t.k:ℝ)^4 := by
  waterfall [h.deck, hG, hn] unfold [bill, chi]

end Valid
end Node

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
