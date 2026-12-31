module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Agree

/-! # Credentials for the constraints at thread actors -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace PIT.Folio
open DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι}

/-- Removing a thread unit actor: raw right unitor passive edge. -/
def Open.last (o : F.Open) (x : F.seeds.Obj) :
    F.seeds.edge (F.plus x (tUnit _)) x :=
  o.clear.static F.eff (F.plus x (tUnit _)).1 x.1 rfl
    (fun i => (M.bench i).F.map (tRUnit (x.1.1.aux i)).hom)
    (.of_forall fun i => (M.bench i).s.supports_passive _ _) x.2

/-- Reassociating thread actors: raw associator passive edge. -/
def Open.join (o : F.Open) (x : F.seeds.Obj) (t u : F.thread) :
    F.seeds.edge (F.plus (F.plus x t) u) (F.plus x (t ⊗ₒ u)) :=
  o.clear.static F.eff (F.plus (F.plus x t) u).1 (F.plus x (t ⊗ₒ u)).1 rfl
    (fun i => (M.bench i).F.map (tAssoc (x.1.1.aux i) (t.1 i) (u.1 i)).hom)
    (.of_forall fun i => (M.bench i).s.supports_passive _ _) x.2

namespace Prompt.Cue
variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {L : Lab ι} {m : Seal.Mode} {q : F.Prompt L m A}
  {e : ActionA (F.V L m) A}

/-- The passive edges for threading give the constraints on the nose. -/
structure Steps (c : q.Cue e) (o : F.Open) : Prop where
  last (x) :
    e.map (aid (F.X L m x)) q.c.via.unit.hom ≫ₐ
      (c.sit x _).hom ≫ₐ F.line L m (o.last x) = (e.unit _).hom
  join (x t u) :
    e.map (c.sit x t).hom (aid (q.c.via u)) ≫ₐ
      (c.sit (F.plus x t) u).hom ≫ₐ
      F.line L m (o.join x t u) =
      (e.assoc _ _ _).hom ≫ₐ
        e.map (aid _) (q.c.via.mul t u).hom ≫ₐ (c.sit x _).hom

end Prompt.Cue
end PIT.Folio
namespace Tale
open PIT DG _root_.CategoryTheory

class Golden : Prop where
  steps {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode} {q : F.Prompt L m A}
    {e : ActionA (F.V L m) A} {c : q.Cue e}
    (_ : ∃ n, F.studio.Valid L n) (h : c.Plays) :
    c.Steps h.op

  unital {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
    {M : Machine I} {R : M.Revision}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
    {s : Bench.Setting U M.bench}
    {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
    {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
    {a : Pan f L m c} {b : Pan f' L m c}
    {j : (pin f U).hedge.Includes (pin f' U).hedge}
    {k : (relief (pin f U).eff).Map (relief (pin f' U).eff)}
    {d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C}
    {g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k)}
    {v : a.e.action.Move b.e.action (acFunctor d.h)} :
    a.Ready → b.Ready → Copy a b j k d g v →
    ∀ x, Unital v ((pin f U).X L m x)

end Tale
end OAI.NumberTheory.Langlands.LatticeModifications
