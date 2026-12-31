module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate.Spin

/-!
# Buoy criterion for credit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Hold Stereo

variable [Serre.Available.{0}]

abbrev Starlight.harbor (f : Starlight) (U : UFrame I) (m : f.records I) (F : Face) :=
  (f.years I).harbor U F m

structure Pearl (f : Starlight) (U : UFrame I) (m : f.records I) (F : Face) extends Buoy I f.K where
  marked : mark = m.mark F
  valid : toBuoy.Valid (f.harbor U m F)
  wave : Wave (f.years I) U m F (toBuoy.batch (f.harbor U m F)) fare (fun i => (bag i).width) 1

variable {F : Face}

abbrev Pearl.year (x : Pearl f U m F) (i) := (x.bag i).width

abbrev Pearl.slate (x : Pearl f U m F) : Slate f U m :=
  ⟨x.batch (f.harbor U m F), by
    have h : HasRoom U (f.lamp m) _ := x.valid.holds
    obtain ⟨c,b⟩ := h
    exact ⟨c,b.mono fun i hi => (Slate.glow_len _ i).symm.trans_le hi⟩⟩

def Punch {Z : Type} (t : Twin) (U : UFrame I) (m : f.records I)
    (r : Recipe U (f.lamp m) Z) (wide : Qty → Prop) :=
  ∀ (x : Pearl f U m t.fx) (y : Pearl f U m t.fy),
    wide (x.fare+y.fare) →
    Wave _ U m t.face (x.slate.box.mul y.slate.box) (x.fare+y.fare) (x.year+y.year) 1 →
    ∀ z p, (f.see U).sub p = (x.slate.fuse y.slate).pull (r.k (x.fare+y.fare) _ z) →
      stepBank U _ p 0

theorem Punch.thin {Z : Type} {t : Twin} {r : Recipe U (f.lamp m) Z} {wide cut}
    (h : Punch t U m r wide) (w : ∀ q, cut q → wide q) :
    Punch t U m r cut :=
  fun x y c => h x y (w _ c)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
