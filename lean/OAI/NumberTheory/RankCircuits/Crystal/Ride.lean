/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Headlight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

open Growth HX Classical
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable [PlaceAPI]
variable (z : Station) {s t : Slot} {p : HPrime} {w w' : z.Cabs}

@[internal] def Road (s t : Slot) (p : HPrime) :=
  z.Pairing s t p 1 ∧ ¬ z.k.Ram p

variable (r : z.Road s t p)

include r
private lemma beam_lamp (hw : w.Ignites p) :
    let b := z.beam s t p (w.lamp p) (w.loToHi.lamp p)
    b.comp (z.lo s t p) =
      (z.lo s t p).comp (z.fly s p .canon .canon (w.lamp p)) ∧
    b.comp (z.hi s t p) =
      (z.hi s t p).comp (z.fly t p .canon .canon (w.loToHi.lamp p)) :=
  z.beam_comm r.1 (z.lamp_ok_of_ignites hw) (z.lamp_ok_of_ignites hw.loToHi)
    (z.coherent_unram r.2 _) (z.coherent_unram r.2 _) (w.focus r.2)

lemma lamp_beam_bij (hw : w.Ignites p) :
    (z.beam s t p (w.lamp p) (w.loToHi.lamp p)).Bijective := by
  apply Hom.Surjective.bijective _ le_rfl
  intro _ x
  obtain ⟨y,hy⟩ := (z.lo_surj r.1).comp (z.fly_bijective_of_readyPilotY
    r.1.low r.1.has z.valid_canon (z.readyPilotY_lamp r.2 hw ..)).2 x
  rw [← (beam_lamp z r hw).1, Hom.comp_apply] at hy
  exact ⟨_,hy⟩

omit r

/-- Ride an aligned lens by branch matrices, specified in **low** coordinates.
Intended use when `Road` and `Ignites`. -/
def lensDrive (s t : Slot) (p : HPrime) (w : z.Cabs) : (z.Lens s t p).Aut :=
  if h : z.Road s t p ∧ w.Ignites p then ⟨_, z.lamp_beam_bij h.1 h.2⟩ else 1

@[legal] theorem legal_lensDrive : Legal z.lensDrive := by unfold lensDrive; legal

include r
lemma lensDrive_lo (hw : w.Ignites p) :
    (z.lensDrive s t p w).comp (z.lo s t p) =
      (z.lo s t p).comp (z.fly s p .canon .canon (w.lamp p)) := by
  rw [lensDrive,dite_eq_left ⟨r,hw⟩]
  exact (beam_lamp z r hw).1

lemma lensDrive_hi (hw : w.Ignites p) :
    (z.lensDrive s t p w).comp (z.hi s t p) =
      (z.hi s t p).comp (z.fly t p .canon .canon (w.loToHi.lamp p)) := by
  rw [lensDrive,dite_eq_left ⟨r,hw⟩]
  exact (beam_lamp z r hw).2

lemma lensDrive_hiOn {T} (hT : z.Live T) (le : t ≤ T) (hw : w.Ignites p) :
    (z.lensDrive s t p w).comp (z.hiOn s t T p) =
      (z.hiOn s t T p).comp (z.fly T p .canon .canon (w.loToHi.lamp p)) := by
  rw [hiOn, ← Hom.comp_assoc, z.lensDrive_hi r hw]
  rw [Hom.comp_assoc,Hom.comp_assoc,z.resY_fly hT le r.1.has z.valid_canon z.valid_canon
    (z.flies_lamp r.2 hw.loToHi ..)]

omit r [PlaceAPI] in
private lemma via_surj {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {f g : Y.Aut}
    {b : X ⟶ₕ Y} (h : b.Surjective) (e : f.comp b = g.comp b) : f = g := by
  ext x
  obtain ⟨y,rfl⟩ := h x
  rw [← Hom.comp_apply, ← Hom.comp_apply, e]

lemma lensDrive_congr (hw : w.Ignites p) (hw' : w'.Ignites p)
    (e : ∀ i : z.k.Iris, i.p = p → ∀ σ, w i σ = w' i σ) :
    z.lensDrive s t p w = z.lensDrive s t p w' := by
  apply via_surj (z.lo_surj r.1)
  rw [z.lensDrive_lo r hw, z.lensDrive_lo r hw', Cab.lamp_congr e]

lemma lensDrive_one : z.lensDrive s t p 1 = 1 := by
  apply via_surj (z.lo_surj r.1)
  rw [z.lensDrive_lo r (.one _),Cab.lamp_one,z.fly_one r.1.low r.1.has z.valid_canon,
    Hom.comp_id]
  exact (Hom.id_comp _).symm

lemma lensDrive_mul (hw : w.Ignites p) (hw' : w'.Ignites p) :
    z.lensDrive s t p (w*w') = z.lensDrive s t p w * z.lensDrive s t p w' := by
  apply via_surj (z.lo_surj r.1)
  rw [z.lensDrive_lo r (hw.mul hw'), Cab.lamp_mul, z.fly_mul r.1.low r.1.has
    z.valid_canon z.valid_canon z.valid_canon (z.flies_lamp r.2 hw ..) (z.flies_lamp r.2 hw' ..),
    ← Hom.comp_assoc, ← z.lensDrive_lo r hw, Hom.comp_assoc, ← z.lensDrive_lo r hw',
    ← Hom.comp_assoc]
  rfl

lemma lensDrive_back (hw : w.Ignites p) :
    z.lensDrive s t p w.back = (z.lensDrive s t p w)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← z.lensDrive_mul r hw.back hw, ← z.lensDrive_one r]
  apply z.lensDrive_congr r (hw.back.mul hw) (.one _)
  intro i e σ
  rw [Cab.mul_apply,Cab.back_apply,Cab.one_apply,(hw i e σ).1.inv_mul]

end Station
end OAI.NumberTheory.RankCircuits.Square
