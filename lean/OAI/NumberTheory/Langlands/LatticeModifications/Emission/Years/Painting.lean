module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-!
# Painting a second tester

Keep bare Years over one set of records. Add yaws, reader,
orders at a counter or in a wedge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply PIT DG

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
    {D D' ι ι' : Type}

/-- Set the options of a second tester. -/
structure Painting (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (D ι : Type) where
  head : Heading D ι
  orders : Orders (x.machine m) D
  reader : Reader (x.machine m) D

def outline (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :
    x.Painting U F m Idle F where
  head := F.plainHead
  orders := (x.stage U).orders m F
  reader := (x.stage U).reader m F

namespace Painting

variable {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records}
    (p : x.Painting U F m D ι)

@[instance_reducible] def edict : Edict (x.machine m) D ι where
  toWharf := x.wharf m U F
  head := p.head
  toOrders := p.orders

@[instance_reducible] def bill : Playbill (x.machine m) D ι where
  edict := p.edict
  grove := ((x.stage U).hedge m F).grove
  stamp := ((x.stage U).bill F m).stamp
  reader := p.reader

lemma outline_bill (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :
    (x.outline U F m).bill = (x.stage U).bill F m := rfl

variable [AddCommGroup D] [AddCommGroup D']

/-- Transporting seeds along literal record inclusion and yaw map. -/
def slide (q : x.Painting U G n D' ι')
    (e : (x.stage U).Includes F m G n)
    (φ : D →+ D') (h : ∀ d, p.head.eff d → q.head.eff (φ d)) :
    p.bill.seeds.Map q.bill.seeds :=
  e.graph.box (relief.reindex φ h)

/-- Seed entry at crossed yaws zero. -/
def door (z : p.head.eff 0) :
    ((x.stage U).bill F m).seeds.Map p.bill.seeds :=
  (Graph.Map.id _).box (relief.reindex 0 (fun _ _ => z))

end Painting
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
