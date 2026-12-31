module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Plan
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Insurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit

/-!
# Every pricing plan backed; live quotes and rates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Wall Pillar Lab

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

namespace Month.Valid
variable {a : Month P k} (h : a.Valid) {x : Qty} {b : v.Yaw}
include h

lemma income {A m} (w : OrdMark v.st x A m) (b : v.Yaw) :
    a.q.income ((a.recipe v.sight).aperture b) A = a.premium x b := by
  have e : v.wide.temper (fun i => (A i).width) = v.wide.here x :=
    Station.variety_eq (s:=v.st) (Station.variety_near w.width) rfl
  suffices a.q.z ((a.recipe v.sight).aperture b) A =
      a.price.pigment (qr (v.m.Q.width (v.head.label x b))) by
    rw [Annual.income,premium,this]
  rw [Annual.z,e]
  change (a.recipe v.sight).z _ _ = a.price.width (qr (v.head.label x b))
  rw [←h.width]
  exact congrArg a.price.width (v.horizon_label x b)

variable [Bakery.Kit] (g : v.m.Good)
variable (lanes : v.m.HasLanes)
include g lanes

lemma backed {D : Type} [AddCommGroup D] (p : v.Plan D) :
    (a.recipe p).Backed p.head :=
  Bakery.Kit.backed v.mild h.ready (h.recipe p lanes g)

lemma charged {D : Type} [AddCommGroup D] (p : v.Plan D) :
    (a.bill p).Backed (v := (P.office k).toViewer) p.head :=
  Bakery.Kit.bill v.mild h.ready (h.recipe p lanes g) (h.bill p g)

lemma quote (l : v.head.live x b) : (P.office k).duo.Quote v.st x b (a.premium x b) := by
  rw [←h.duo]
  intro A m w
  rw [←h.income w]
  exact (h.backed g lanes v.sight).quote l A m (widen_ord w)

lemma rates : (P.office k).duo.Rates v.st v.head := by
  have r := (h.backed g lanes v.sight).rates
  rw [h.duo] at r
  exact {
    white := r.white
    zone := r.zone
    low := fun l A m w => r.low l A m (widen_ord w)
    anti := h.anti
    kill := fun l A m w => r.kill l A m (widen_ord w)
    bounded := fun l A m w => r.bounded l A m (widen_ord w) }

end Month.Valid
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
