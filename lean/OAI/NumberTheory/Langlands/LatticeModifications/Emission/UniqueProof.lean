module

import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Revoice

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Unique
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.Screening
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Headwind

/-!
# Uniqueness from density
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

namespace Lot.Footage
variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}

variable {ι : Type} {M : Lab ι} {m : Seal.Mode}
variable {X : Screen x e M} {Y : Screen y e M}
variable {R : ∀ i, Screen (u.row i) e M} {S : ∀ i, Screen (v.row i) e M}

variable [SealLaw] [BookLaw]

lemma Shows.unique {f g} {n d} (a : u.Shows m X R f) (b : u.Shows m X R g)
    (ready : X.scene.Ready) (dense : X.scene.Dense m (u.toSeed e))
    (bx : (X.sec m).P.Bench d) (s : (u.listing m R).Stock n) : f = g := by
  have := s.finite
  obtain ⟨p⟩ : Nonempty ((((X.gen m).pre (u.toSeed e)).post f.h) ≅
      (((X.gen m).pre (u.toSeed e)).post g.h)) := by
    rw [← core]
    exact a.prints.glimmers b.prints s.inPrint.valid s.inPrint.thin
      (.of_iso fun i => ⟨Iso.refl _⟩)
  have adm : (u.listing m R).book.P.Admits M (.id _) := Chart.admits _ (Route.enters_id _)
  exact dense.unique ready
    (p := (u.listing m R).book.newPrice (.id _))
    (fun _ hz => m.complete (s.inPrint.complete (adm.spec hz).mem))
    ⟨fun _ => a.toPassport.shows_new bx s.inPrint.bench adm, ⟨p⟩⟩
    ⟨fun _ => b.toPassport.shows_new bx s.inPrint.bench adm, ⟨Iso.refl _⟩⟩

end Lot.Footage

theorem prove_uniqueLaw [HallLaw] [SealLaw] [DayLaw] [CastLaw] [CanvasLaw]
    [BookLaw]
    (h : ∀ [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] (c : Seal.Mode), RecordLaw K c) :
    UniqueLaw where
  emits x w y := Projector.Emits.uniq (x.dense w _).detects (y.ready.seated _)
  samples := by
    intro _ K _ I L S U W H Z x π p s F m c f g y a b
    let z := x.rewire x.wiresPi
    have t : z.Choir π p s F m := y.rewire _
    have w : ∀ᶠ i in U.f, (z i).Wide := .of_forall x.rewire_wide
    exact Lot.Footage.Shows.unique (u := z.footage π F m) (m := c) (X := z.screen U F m)
      (R := fun i => (z.pull (π.piece i)).screen (Z i) F (m.pull (π.piece i)))
      (f := f) (g := g)
      a b t.full.ready ((h _ c).joint t w) (t.full.bench c) (t.inStock c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
