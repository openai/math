/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

variable {A : z.branch}

namespace Ticket

variable {z} {i : ℕˢ} (a : z.Ticket s x i) (b : z.Ticket s y i)

theorem pull_MM (ha : z.CheapB A) :
    (a.root.prod b.root).cold.pull (z.br s A).graph = z.MM s x y A := by
  have e : (z.br s A).comp (z.ver s (z.powMat z.q (-i))) =
      (z.ver s (z.powMat z.q (-i))).comp (z.br s A) :=
    z.br_scalar_comm a.live a.seat.cheapNeg ha
  change (((z.perron s x i).prod (z.perron s y i)).preimage _).zone = _
  rw [MM]
  congr 1
  ext v
  simp [perron]
  rw [← Hom.comp_apply,e,Hom.comp_apply]
  exact ⟨fun h => a.turnBack.1 h,fun h => by rw [h]⟩

theorem spec_br (hp : z.Has p) (hm : z.Valid (M p)) (hn : z.Valid (N p))
    (ha : z.CheapB A) (hf : z.FliesB s p (M p) (N p) A) :
    (a.deck M).Spec (b.deck N) p (z.br s A) (z.brY s p (M p) (N p) A) := by
  refine Spec.of_le hp ?_
  change z.emit s p i x y (M p) (N p)
    ((a.root.prod b.root).cold.pull (z.br s A).graph) ≤ _
  rw [pull_MM _ _ ha]
  exact z.emit_MM a.live hp a.seat a.wide.width b.wide.width hm hn ha hf

end Ticket

theorem slot_spec_br (hs : z.Live s) (hp : z.Has p) (x y : ℝˢ)
    (hm : z.Valid (M p)) (hn : z.Valid (N p))
    (ha : z.CheapB A) (hf : z.FliesB s p (M p) (N p) A) :
    (z.slot s x M).Spec (z.slot s y N) p (z.br s A) (z.brY s p (M p) (N p) A) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  exact Ticket.spec_br _ _ hp hm hn ha hf

theorem slot_spec_ver (hs : z.Live s) (hp : z.Has p) (x y : ℝˢ)
    (hm : z.Valid (M p)) (hn : z.Valid (N p)) {A : z.mat}
    (ha : z.Cheap A) (hf : z.FliesV s p (M p) (N p) A) :
    (z.slot s x M).Spec (z.slot s y N) p (z.ver s A) (z.verY s p (M p) (N p) A) :=
  z.slot_spec_br hs hp x y hm hn (by simpa) hf

/-- Slot bundle at width zero, constant mode. -/
abbrev home (s : Slot) (m : Mode) : z.curve.Bundle (z.X s) (fun p => z.Y s p m) :=
  z.slot s 0 (.const m)

/-- Local slot reduction. -/
def paint (s : Slot) (p : HPrime) (m : Mode) : (z.X s).Sub → (z.Y s p m).Sub :=
  (z.home s m).red p

@[legal] theorem legal_home : Legal z.home := by unfold home; legal
@[legal] theorem legal_paint : Legal z.paint := by unfold paint; legal

theorem spec_to_home (hs : z.Live s) (hp : z.Has p) (x : ℝˢ)
    (hm : z.Valid (M p)) :
    (z.slot s x M).Spec (z.home s (M p)) p (Hom.id _) (Hom.id _) := by
  rw [← z.changeY_self hs hp hm]
  exact z.slot_spec_change (N := .const (M p)) hs hp x 0 hm hm (z.sub_refl ..)

theorem spec_from_home (hs : z.Live s) (hp : z.Has p) (x : ℝˢ)
    (hm : z.Valid (M p)) :
    (z.home s (M p)).Spec (z.slot s x M) p (Hom.id _) (Hom.id _) := by
  rw [← z.changeY_self hs hp hm]
  exact z.slot_spec_change (M := .const (M p)) hs hp 0 x hm hm (z.sub_refl ..)

theorem slot_red (hs : z.Live s) (hp : z.Has p) (x : ℝˢ)
    (hm : z.Valid (M p)) :
    (z.slot s x M).red p = z.paint s p (M p) := by
  funext U
  have ident {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (V : X.Sub) : (Hom.id _).image V = V := by
    ext; simp [hx_mem]
  simpa only [ident,paint] using (z.spec_from_home hs hp x hm).red_eq (by intro _ _ _; simp) U

theorem home_spec_ver (hs : z.Live s) (hp : z.Has p)
    {m n : Mode} (hm : z.Valid m) (hn : z.Valid n)
    {A : z.mat} (ha : z.Cheap A) (hf : z.FliesV s p m n A) :
    (z.home s m).Spec (z.home s n) p (z.ver s A) (z.verY s p m n A) :=
  z.slot_spec_ver (M := .const m) (N := .const n) hs hp 0 0 hm hn ha hf

theorem home_spec_br (hs : z.Live s) (hp : z.Has p)
    {m n : Mode} (hm : z.Valid m) (hn : z.Valid n)
    (ha : z.CheapB A) (hf : z.FliesB s p m n A) :
    (z.home s m).Spec (z.home s n) p (z.br s A) (z.brY s p m n A) :=
  z.slot_spec_br (M := .const m) (N := .const n) hs hp 0 0 hm hn ha hf

theorem home_spec_change (hs : z.Live s) (hp : z.Has p)
    {m n : Mode} (hm : z.Valid m) (hn : z.Valid n) (h : z.Sub s p m n) :
    (z.home s m).Spec (z.home s n) p (Hom.id _) (z.changeY s p m n) :=
  z.slot_spec_change (M := .const m) (N := .const n) hs hp 0 0 hm hn h

theorem home_spec_res (hs : z.Live s) (ht : t ≤ s) (hp : z.Has p)
    {m : Mode} (hm : z.Valid m) :
    (z.home s m).Spec (z.home t m) p (z.res s t) (z.resY s t p m) :=
  z.slot_spec_res (M := .const m) hs ht hp 0 0 hm

end Station
end OAI.NumberTheory.RankCircuits.Square
