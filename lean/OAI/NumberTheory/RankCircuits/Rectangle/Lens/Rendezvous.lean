/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Joint
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Inlet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

lemma paired_range {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {a : Y ⟶ₕ U} {b : Z ⟶ₕ U}
    (h : a.comp f = b.comp g) (onto : f.Surjective) (fill : b.ker ≤ g.image f.ker) :
    (f.pair g).range = (a.copair (-b)).ker := by
  ext v
  rw [Hom.mem_range,Hom.mem_ker,Hom.copair_apply,Hom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    rw [Hom.pair_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,
      ← Hom.comp_apply,h,Hom.comp_apply]
  · intro l
    obtain ⟨x,e⟩ := onto v.fst
    have k : v.snd - g x ∈ₕ b.ker := by
      rw [Hom.mem_ker,Hom.apply_sub,sub_eq_zero,← l,← e,← Hom.comp_apply,h,Hom.comp_apply]
    obtain ⟨y,p,q⟩ := Hom.mem_image.mp (fill k)
    exact ⟨y+x, by rw [Hom.pair_apply,Hom.apply_add,Hom.apply_add,q,sub_add_cancel,
      Hom.mem_ker.mp p,e,zero_add]; simp⟩

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] {z : Boat} [Fair z] {p : HPrime}
variable {s t : Slot} {k : ℕˢ} {x : ℝˢ}

namespace Hinge
variable (h : z.Hinge s t p k) (hx : z.Width x)
include h hx

lemma canPair :
    CanDraw (z.stageY p x) (z.deckPair s t p) (z.tailstock (p := p)) z.stock
      (z.keelLens s t) (z.rimLens s t) 1 := by
  have m := h.model_deckPair
  refine ⟨z.master_fitsY h.has hx.strip,m,Rod.sends_one.mpr ?_,Rod.sends_one.mpr ?_⟩
  · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_joint ..))
  · exact sup_le m.high (Wind.mono _ (z.earth_joint ..))

lemma toPort : h.canPort.draw.comp (h.canPair hx).draw = z.launch s p x :=
  (h.canPort.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.low hx.strip) (one_mul _)

lemma toStar : h.canStar.draw.comp (h.canPair hx).draw = z.launch t p x :=
  (h.canStar.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.high hx.strip) (one_mul _)

lemma sights_launch :
    (z.sightLo s t p).comp (z.launch s p x) = (z.sightHi s t p).comp (z.launch t p x) := by
  rw [← h.toPort hx,← h.toStar hx,← Hom.comp_assoc,h.fiberComm,Hom.comp_assoc]

lemma fullJoint (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((h.canPair hx).draw.comp (z.lunar p x s.a s.b)).Surjective := by
  have hs := h.low; have ht := h.high; have hp := h.has
  exact z.floodArc hx h.model_deckPair (h.canPair hx).paints (z.earth_joint ..)
    (h.split.joint_roof _) (fun c off => h.off_joint ((h.fit.lit c).not.mp off) _)
    (fun _ _ hy m _ => h.joint_extra hy m (by rtrop))

lemma sights_fill (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).pair (z.launch t p x)).image (z.lunar p x s.a s.b).range =
      ((z.sightLo s t p).copair (-(z.sightHi s t p))).ker := by
  have e : (z.launch s p x).pair (z.launch t p x) =
      (h.canPort.draw.pair h.canStar.draw).comp (h.canPair hx).draw := by
    rw [← h.toPort hx,← h.toStar hx]; ext; simp [Hom.pair_apply,Hom.comp_apply]
  have b := Hom.range_eq_top_iff.mpr (h.fullJoint hx l)
  unfold Hom.range at b ⊢
  rw [e,Hom.image_comp,← Hom.image_comp (h.canPair hx).draw,b]
  exact paired_range h.fiberComm h.fullPort h.fiberFill
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
