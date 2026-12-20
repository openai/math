/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold
public import OAI.NumberTheory.RankCircuits.Rectangle.ResSlice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

lemma cancel_surj {f : U ⟶ₕ V} (hf : f.Surjective) {g h : V ⟶ₕ W}
    (eq : g.comp f = h.comp f) : g = h := by
  ext x
  obtain ⟨y,rfl⟩ := hf x
  simpa using Hom.congr eq y


/-- Radial piece, same thickness. -/
structure Piece (z : Station) (t s : Slot) : Prop where
  live : z.Live s
  le : t ≤ s
  thick : t.t = s.t

namespace Piece
variable {z : Station} {t s : Slot} (h : Piece z t s)
include h

theorem thin (r) : Piece z (t.thin r) (s.thin r) := by
  refine ⟨h.live.mono (s.thin_le r), Slot.thin_both h.le _, ?_⟩
  unfold Slot.thin
  split <;> simp [h.thick]


def inc : z.X t ⟶ₕ z.X s :=
  (z.res s t).epiDesc _ (z.res_surj h.live h.le) (z.ker_res h.live h.le h.thick).le

lemma inc_res : h.inc.comp (z.res s t) = (z.rad s).slice t.a t.b := by
  ext; simp [inc]

lemma res_inc : (z.res s t).comp h.inc = Hom.id _ := by
  apply cancel_surj (z.res_surj h.live h.le)
  rw [Hom.comp_assoc,h.inc_res,z.res_slice h.live h.le,Hom.id_comp]


lemma inc_br {A} (ha : z.CheapB A) :
    h.inc.comp (z.br t A) = (z.br s A).comp h.inc := by
  apply cancel_surj (z.res_surj h.live h.le)
  rw [Hom.comp_assoc, ← z.res_br h.live h.le ha, ← Hom.comp_assoc,
    h.inc_res,Hom.comp_assoc,h.inc_res]
  symm
  exact RadialView.slice_intertwine (fun x => (z.rad_br h.live ha x).symm) _ _

lemma thin_inc (r) :
    (z.res s (s.thin r)).comp h.inc = (h.thin r).inc.comp (z.res t (t.thin r)) := by
  apply cancel_surj (z.res_surj h.live h.le)
  rw [Hom.comp_assoc,h.inc_res, RadialView.slice_intertwine (z.res_rad h.live (s.thin_le r)),
    Hom.comp_assoc,z.res_comp h.live h.le (t.thin_le r),
    ← z.res_comp h.live (s.thin_le r) (h.thin r).le,
    ← Hom.comp_assoc,(h.thin r).inc_res]
  simp [Slot.a,Slot.b]

lemma inc_ramp : (z.rampX t).Via h.inc (z.rampX s) :=
  (z.rampX_follows (h.live.mono h.le)).via (z.rampX_follows h.live)
    fun r _ => Stairs.move_ker (h.thin_inc r)

end Piece
end OAI.NumberTheory.RankCircuits.Collision
