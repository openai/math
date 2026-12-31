module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.LeakAmp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat

/-!
# Silver lining

At a ward, full width-only (yaw-zero) shot payment for arbitrary shots.
In particular in the bare edict.
Use in bow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

theorem Ward.silver [HarborCore]
    {s : Station I} {o : Office M D} {h : Heading D ι} {B}
    (w : Ward s o.duo h B) {p : Sheet M.N D}
    (u : FreeParcel s p) (n : 0 ≤ p.tag.width) (y : p.tag.yaw = 0)
    (f : Shot M p.box) : o.Pays s s.Open false p f := by
  have opens {x a} (z : o.duo.zone x a) : s.F.White (x+p.tag.width) :=
    white_more (w.rates.white z) u.approaches.supports n
  have holds {x a} (z : o.duo.zone x a) :=
    w.holds x a z _ (opens z) (le_add_of_nonneg_right n)
  refine ⟨n,fun _ _ z => ?_,?_⟩
  · rw [y,add_zero]; exact (holds z).1
  intro x a z A m mark op fit g c r t vr vt
  rw [y, add_zero, Bool.or_false]
  let P := o.duo.cut a c
  let one : Scalars o.lamp := fun _ => AT.id _
  have compat : Compat s one :=
    .of_forall fun i X E => ((o.lamp i).eye.active.wr_aid X E).symm
  have k : OrdLE s (x+p.tag.width) (P.push one) P := by
    intro A m _
    refine tendsto_const_nhds.congr fun i => ?_
    symm
    change (o.lamp i).gap ((aid _).push _) _ / _ = 0
    rw [Mor.aid_push,Lamp.gap_low _ le_rfl,zero_div]
  refine (Tariff.silvered compat (HarborCore.reckon w.toAnchor) u w.full mark
    op fit (opens z) ((holds z).2 c) k (f.tape o.mask) vr vt).congr ?_
  intro i
  dsimp only [Tariff.tinted]
  change (o.lamp i).gap ((aid _).push _) _ / _ = _
  rw [Mor.aid_push]
  rfl

theorem Bare.Dock.fired [OpenWater] [HarborCore] [Bare.Hand]
    {v : Viewer M} {w : Wharf M} (d : Bare.Dock w.st v.lamp) {p : Sheet M.N Idle}
    (h : FreeParcel w.st p) (n : 0 ≤ p.tag.width) (f : Shot M p.box) :
    (bare w v).fired false p f := by
  have q := (Bare.Hand.ready d).fluent
  exact (d.aboard.sail.ward _ _ q.heading q.regular.toRates q.regular.stretch).silver
    h n (Subsingleton.elim ..) f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
