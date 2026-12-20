/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Glass

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Axis
variable (h : z.SplitJoint s t p)
include h

lemma polaris_stern (g : z.stroke 1 ◃ z.plain (p := p) s ≤ z.slit s t) :
    (z.polaris (p := p) s t).Sends (z.stern s .canon) (z.rimLens s t) := by
  rw [← Rod.pull_iff,rimLens,Wind.pull_blow,h.pull_polaris,stern,
    ← z.stroke_four_two,Wind.swap, Wind.le_iff]
  exact (z.stroke_anti (by norm_num : (1:ℕˢ) ≤ 4) _).trans g

lemma polaris_bow :
    (z.polaris (p := p) s t).Sends (z.bowtop s .canon) (z.ovalLens s t) :=
  (Wind.sends ..).mpr h.sends_polaris

lemma polaris_full :
    z.ovalLens (p := p) s t ≤
      z.rimLens s t ⊔ (z.polaris s t).send (z.bowtop s .canon) := by
  rw [ovalLens,rimLens,bowtop,Wind.send_blow,← Wind.sup,Wind.le_iff]
  exact h.polaris_onto

end Axis

namespace LensOnAir
variable (h : z.LensOnAir s t p)
include h

lemma portSide :
    Model (z.hull s p .canon) (z.stern (p := p) s .canon) (z.bowtop s .canon) := by
  obtain ⟨_,h⟩ := h; exact z.model_hull h.has h.low z.valid_canon

lemma starSide :
    Model (z.hull t p .canon) (z.stern (p := p) t .canon) (z.bowtop t .canon) := by
  obtain ⟨_,h⟩ := h; exact z.model_hull h.has h.high z.valid_canon

end LensOnAir

variable (z)

/-- Projection from low slot via CRT selector. -/
def sightLo (s t : Slot) (p : HPrime) :
    (z.hull s p .canon).obj ⟶ₕ (z.glass s t p).obj :=
  render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris s t)
    (fun h _ => ⟨h.portSide.fits,h.glass⟩)

def sightAux (s t : Slot) (p : HPrime) :
    (z.hull t p .canon).obj ⟶ₕ (z.glass s t p).obj :=
  render (z.LensOnAir s t p) _ _ _ _ _ _ (z.polaris t s)
    (fun h _ => ⟨h.starSide.fits,h.glass'⟩)

/-- The high branch uses the opposite sign. -/
def sightHi (s t p) := -(z.sightAux s t p)

@[legal] theorem legal_sightLo : Legal z.sightLo := by unfold sightLo; legal
@[legal] theorem legal_sightAux : Legal z.sightAux := by unfold sightAux; legal
@[legal] theorem legal_sightHi : Legal z.sightHi := by unfold sightHi; legal

namespace Hinge
variable {z} (h : z.Hinge s t p k)
include h

lemma plot_Lo :
    Plot _ _ (z.sightLo s t p) (z.stern s .canon) (z.bowtop s .canon)
      (z.rimLens s t) (z.ovalLens s t) (z.polaris (p := p) s t) :=
  plot_render h.air h.has (Axis.polaris_stern (z := z) h.split h.stroke_slits.1) (Axis.polaris_bow (z := z) h.split)

lemma plot_aux' :
    Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
      (z.rimLens t s) (z.ovalLens t s) (z.polaris (p := p) t s) :=
  plot_render h.air h.has (Axis.polaris_stern (z := z) h.split.swap h.stroke_slits.2)
    (Axis.polaris_bow (z := z) h.split.swap)

lemma plot_aux :
    Plot _ _ (z.sightAux s t p) (z.stern t .canon) (z.bowtop t .canon)
      (z.rimLens s t) (z.ovalLens s t) (z.polaris (p := p) t s) := by
  rw [rim_swap,oval_swap]; exact h.plot_aux'

lemma marks_Lo :
    Marks _ (z.sightLo s t p).ker (z.stroke 2 ◃ z.slit (p := p) s t) := by
  have m := h.plot_Lo.ker
  rwa [rimLens,Wind.pull_blow,h.split.pull_polaris] at m

lemma full_Lo : (z.sightLo s t p).Surjective :=
  h.plot_Lo.surj h.air.portSide h.air.glass (Axis.polaris_full (z := z) h.split)

lemma marks_Hi :
    Marks _ (z.sightHi s t p).ker (z.stroke 2 ◃ z.slit (p := p) t s) := by
  have e : (z.sightHi s t p).ker = (z.sightAux s t p).ker := by
    ext; simp [sightHi,Hom.mem_ker,Hom.neg_apply]
  rw [e]
  have m := h.plot_aux'.ker
  rwa [rimLens,Wind.pull_blow,h.split.swap.pull_polaris] at m

lemma full_Hi : (z.sightHi s t p).Surjective := by
  have g := h.plot_aux'.surj h.air.starSide h.air.glass' (Axis.polaris_full (z := z) h.split.swap)
  intro _ x; obtain ⟨y,e⟩ := g (-x)
  exact ⟨y, by rw [sightHi,Hom.neg_apply,e,neg_neg]⟩
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
