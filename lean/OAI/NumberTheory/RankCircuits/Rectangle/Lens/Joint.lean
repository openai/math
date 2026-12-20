/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma CanDraw.plot {z : Boat} [Fair z] {X Y : z.Stage} {K L P Q : z.soil p} {r}
    (h : CanDraw X Y K L P Q r) : Plot X Y h.draw K L P Q r :=
  ⟨h.paints,h.source,h.target.fits,h.low,h.high⟩

@[internal] abbrev keelLens (s t : Slot) : z.soil p := z.stroke 6 ◃ z.joint s t

/-- Slot-window analogue at joint lattice. -/
def deckPair (s t : Slot) (p : HPrime) :=
  z.theater (z.keelLens (p := p) s t) (z.rimLens s t)
variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma model_deckPair :
    Model (z.deckPair s t p) (z.keelLens (p := p) s t) (z.rimLens s t) :=
  z.theater_model h.has (h.joint_sea (by norm_num))
    (z.stroke_anti (by norm_num) _)
    ((z.gust_le ..).trans (h.split.joint_roof _))

lemma canPort :
    CanDraw (z.deckPair s t p) (z.hull s p .canon)
      (z.keelLens (p := p) s t) (z.rimLens s t) (z.stern s .canon) (z.bowtop s .canon) 1 :=
  ⟨h.model_deckPair.fits,h.air.portSide,
    Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..)),
    Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..))⟩

lemma canStar :
    CanDraw (z.deckPair s t p) (z.hull t p .canon)
      (z.keelLens (p := p) s t) (z.rimLens s t) (z.stern t .canon) (z.bowtop t .canon) 1 :=
  let a := (z.joint_le (p := p) s t).trans inf_le_right
  ⟨h.model_deckPair.fits,h.air.starSide,
    Rod.sends_one.mpr (Wind.mono _ a),Rod.sends_one.mpr (Wind.mono _ a)⟩

lemma fullPort : h.canPort.draw.Surjective := by
  refine h.canPort.plot.surj h.model_deckPair h.air.portSide ?_
  rw [Rod.one_send,rimLens,bowtop,← plain,z.plain_eq,Wind.sup,z.ghost_wind]
  exact sup_le ((Wind.mono _ (z.earth_joint ..)).trans le_sup_right)
    ((z.ghost_stern ..).trans le_sup_left)

lemma fiberComm :
    (z.sightLo s t p).comp h.canPort.draw = (z.sightHi s t p).comp h.canStar.draw := by
  rw [sightHi,
    show (- (z.sightAux s t p)).comp _ = -( (z.sightAux s t p).comp h.canStar.draw) from
      Hom.ext (fun _ => by simp [Hom.neg_apply,Hom.comp_apply]),
    eq_neg_iff_add_eq_zero]
  have g := (h.plot_Lo.comp h.canPort.plot).add (h.plot_aux.comp h.canStar.plot)
  refine g.paints.eq_of (g.target.paints_zero _) g.source g.target ?_
  rw [mul_one,mul_one]
  intro c x hx
  rw [Rod.sub_hit,Rod.zero_hit,sub_zero]
  exact ((Wind.sends ..).mpr h.split.sends_sum) hx

lemma fiberFill :
    (z.sightHi s t p).ker ≤ h.canStar.draw.image h.canPort.draw.ker := by
  have a := h.model_deckPair.marks_top.inf h.canPort.plot.ker
  rw [top_inf_eq,Rod.one_pull] at a
  have b := h.canStar.paints.image h.model_deckPair h.air.starSide a
    (le_inf h.model_deckPair.le (Rod.sends_one.mp h.canPort.low)) inf_le_left
    h.canStar.low (h.canStar.high.on inf_le_left)
  refine h.marks_Hi.le b ((Wind.mono _ h.split.swap.slit_fill).trans ?_)
  rw [Rod.one_send,Wind.sup, Wind.inf,z.ghost_wind,z.ghost_wind,z.joint_swap]
  exact sup_le_sup (z.ghost_stern ..) (inf_le_inf le_rfl (z.ghost_stern ..))
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
