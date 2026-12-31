module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs.GermOps

/-!
# Interpreting dynamic fees in a scanner
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}

variable {H : Heart} {Z : DGCat.{0}}

structure Bandstand (s : Scanner Z) (H : Heart) where
  ink : AF H.C s.L.heart
  complete : LengthComplete H.C
  good : s.Good

variable {s : Scanner Z} (B : Bandstand s H)

abbrev Bandstand.print : H.C ⥤ s.L.C.Obj := (Mint.mk s.L B.ink).up

abbrev Bandstand.blend (a : Flute x U F m s.high H) : Gleaner x U m :=
  ⟨s.L,a.via.seq B.ink⟩

abbrev Stand.net (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.garden U F m).grove.graph

abbrev Stand.vertex (v : (net x U F m).Obj) : (bill x U F m).seeds.Obj := (v,0)


set_option backward.isDefEq.respectTransparency.types false in
/-- The flutes use the slot's actual year even when `ok` uses a larger layout.
All fees of licensed arrows (`ok`) concretely lift, as do the gate fees.
See `Sound` and `Bridge`. -/
structure Tour (θ : (venue x U F m).C ⟶ Z) (a : Flute x U F m s.high H) where
  scales : a.via.Scales 1
  good : (B.blend a).Good 1
  draw : Draw x U F m (B.blend a)
  peer t : θ.h ⋙ s.read t ≅ see x U F m (B.blend a) (a.tick t)
  live v : ∀ᶠ t in s.high, (bill x U F m).roll.live (vertex v) (a.tick t)

namespace Tour

variable {B}
variable {θ : (venue x U F m).C ⟶ Z} {a : Flute x U F m s.high H} (A : Tour B θ a)
variable {θ' : (venue x' U' F' m').C ⟶ Z} {b : Flute x' U' F' m' s.high H} (D : Tour B θ' b)
variable {v : (net x U F m).Obj} {w : (net x' U' F' m').Obj}

abbrev obj (_ : Tour B θ a) (v : (net x U F m).Obj) : Z.Obj :=
  θ.h.obj ((posGen x U F m).obj v)

abbrev calib t (h : (bill x U F m).roll.live (vertex v) (a.tick t)) :
    (s.read t).obj (A.obj v) ≅ B.print.obj ((a.tube.rate v.val).obj t) :=
  (A.peer t).app _ ≪≫ take A.draw (vertex v) (a.tick t) h


/-- Fee of an arrow in `Z`. -/
def Reads (f : A.obj v ⟶ D.obj w) (g : a.tube.rate v.val ⟶ b.tube.rate w.val) : Prop :=
  ∀ᶠ t in s.high, ∀ h k,
    (s.read t).map f ≫ (D.calib t k).hom =
      (A.calib t h).hom ≫ B.print.map (Germs.rep g t)

def Lifts (v : (net x U F m).Obj) (w : (net x' U' F' m').Obj)
    (g : a.tube.rate v.val ⟶ b.tube.rate w.val) : Prop :=
  ∃ f, A.Reads (v := v) (w := w) D f g

def Sound : Prop :=
  ∀ v w e, a.ok e → A.Lifts A v w (a.tube.stroke e)

structure Bridge (g : Tube.Gate a.tube b.tube) : Prop where
  left : A.Sound
  right : D.Sound
  lifts v w f : g.allows f → A.Lifts D v w f.hom

end Tour

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
