module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket
public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# Comparing actual tickets at samples

Sometimes we have matching of the seed assignments themselves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Filter
open Venue (mix)
open Catalog (family)

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}

def Promise (A : Scene L) (m : Seal.Mode)
    (U : UFrame I) (B : I → Scene L) (n : Seal.Mode) (W : I → Venue M)
    (g : A.seed.Rep (mix U W).C.Obj) (g' : ∀ i, (B i).seed.Rep (W i).C.Obj)
    (F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C) : Prop :=
  ∀ (V : I → Venue L), (family U V).bup.Valid →
    ∀ (h : ∀ i, (W i).C ⟶ (V i).C) (k : ∀ i, ((B i).sec n).C ⟶ (V i).C) {H K},
    (family U W).bup.Via (family U V).bup id h H →
    (family U (fun i => (B i).sec n)).bup.Via (family U V).bup id k K →
    (∀ᶠ i in U.f, Nonempty (((B i).gen n).post (k i).h ≅ (g' i).post (h i).h)) →
    Nonempty ((A.gen m).post (F ≫ K).h ≅ g.post H.h)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
