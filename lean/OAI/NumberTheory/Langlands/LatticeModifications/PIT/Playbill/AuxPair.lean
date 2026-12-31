module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder

/-!
# Pure auxiliary endomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT.Playbill

open Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}


/-- Auxiliary active endomorphism at seed. -/
abbrev EndAux (B : Playbill M D ι) (x : B.seeds.Obj) :=
  ∀ i, (M.bench i).Arr ((B.grove.grain x.1).aux i) ((B.grove.grain x.1).aux i)

structure Auxiliary (B : Playbill M D ι) (x : B.seeds.Obj) where
  f : B.EndAux x
  supports : ∀ᶠ i in B.grove.hedge.st.U.f,
    (M.bench i).s.Supports (B.grove.hedge.region i) (f i)
  safe : ∀ᶠ i in B.grove.hedge.st.U.f, B.grove.hedge.guard.Safe i (f i)

variable {x : B.seeds.Obj}

lemma Auxiliary.legal (e : B.Auxiliary x) :
    B.grove.hedge.Legal (Shoot.fromWire M (B.grove.grain x.1) (B.grove.grain x.1) rfl e.f) :=
  Hedge.Legal.fromWire rfl _ e.supports e.safe

def Auxiliary.edge (e : B.Auxiliary x) : B.seeds.edge x x :=
  .horizontal (G := B.grove.graph) (H := relief B.edict.head.eff) (x := x.1) (y := x.1)
    ⟨Shoot.fromWire M _ _ rfl e.f, e.legal⟩ x.2

/-- One-sided annual width factorization `g≫f=τ` on the wide auxiliary wire. -/
def Auxiliary.Partners (v : Viewer M) (f g : B.Auxiliary x) : Prop :=
  ∀ᶠ i in B.edict.st.U.f,
    (v.lamp i).eye.map (g.f i) ≫ₐ (v.lamp i).eye.map (f.f i) =
      (v.lamp i).τ.app _

end PIT.Playbill
end OAI.NumberTheory.Langlands.LatticeModifications
