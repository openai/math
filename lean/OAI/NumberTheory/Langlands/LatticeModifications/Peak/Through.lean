module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Month.Valid.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Platform

/-!
# Through payment for buttons called on Wheel layers

A single Rider: its road doesn't depend on Wheel layer. This pays
not just for uniform Wheel Steps (the Platform requirement), but
Steps allowed to vary per layer (Legacy requirement), since the Road
is attached to the size label and not the Step.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Filter


variable {r : Roster} {S : Wall.Shape r} {F : Face} {m : Mount S F}

lemma Mount.Wide.add_silver {x y} (h : m.Wide x) (k : m.Q.Silver y) :
    m.Wide (x+y) := by
  rw [Wide,map_add,map_add]
  exact ⟨h.1.add_nonneg k.1, h.2.add k.2.1⟩

namespace Arena
variable {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {k : v.Pick}

variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L} {n : ℕ}
variable {w : Qty} {b : x.P.Yaw}

lemma zone_ramp (g : v.m.IsRamp i.map)
    (p : x.edict.head.live w b) {u d} (z : v.m.zone (U:=v.U) u d) :
    v.m.zone (u+w) (d+v.m.convert i.map v.U b) := by
  rw [Mount.zone,v.m.label_add,← g.forward _ p.1,map_add,← g.good.qr_mat g.mount.healthy]
  refine ⟨fun j hj => ?_, z.2.add_silver (g.good.silver g.mount.healthy p.2.1)⟩
  rw [Pi.add_apply,z.1 j hj,p.1 j (fun q => hj (g.sub q)),add_zero]

variable {Y : Fin n → v.Years → Tokens} {E : Battery v.machine}

lemma walks (f : ∀ j, StepOp (Y j) E) {w : Qty} {b : v.Yaw}
    {a : Month P k} (h : a.Valid)
    (hw : WalksFee v.wide (a.recipe v.sight).duo v.sight.head w b f) :
    WalksFee v.st (P.office k).duo v.head w b f := by
  rw [←h.duo]
  exact {
    plain := hw.plain
    raises := hw.raises
    pay := fun z j c A m w g => hw.pay z j c A m (widen_ord w) (widen_fits g)
    cube := fun x a l A m w g => hw.cube x a l A m (widen_ord w) (widen_fits g) }

variable [Bakery.Kit]

lemma through (lanes : v.m.HasLanes) (g : v.m.IsRamp i.map)
    {a : Month P k} (h : a.Valid) (e : Escort a i c)
    (p : x.edict.head.live w b) (amp : c.dim < n)
    (team : Bakery.Team v.wide w Y)
    (f : ∀ j, StepOp (Y j) E) (y : ∀ j, Button v.machine (Y j)) (play : Plays v.wide f y)
    (win : ∀ j, ∀ᶠ t in v.U.f, c.win w b (Y:=Y j ∘ Prod.mk t) (fun m => y j (t,m))) :
    WalksFee v.st (P.office k).duo v.head w ((v.legacy i).yaw b) f := by
  obtain ⟨d,r,s⟩ := e.road p
  exact walks f h ((h.backed g.mount lanes v.sight).walks (R:=d.j) (e:=d.e) team
    ⟨r.sound,r.mix,r.dim.trans_lt amp,r.live,r.width,r.fee,fun _ _ => zone_ramp g p,
     y,play,fun j => s _ _ (win j)⟩)

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
