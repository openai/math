module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.BP.Flight
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Underlying bare passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab
open Venue (mix)

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A B : Scene L} {X : Gadget A M} {Y : Gadget B M}
  {m : Seal.Mode} {p : Route ι κ} {r : ℝ}

theorem Escort.passport {f F} (e : Escort m p X Y f F r) :
    (A.sec m).Passport (B.sec m) (.id _) r f :=
  have := e.left.staffed.finite
  .of_shows e.left.staffed.bench e.right.staffed.bench (Route.enters_id _)
    (fun _ hz => e.run hz)

theorem Fly.passport {f} (e : Fly m p X Y f r) :
    (A.sec m).Passport (B.sec m) (.id _) r f := by
  induction e with
  | nil => exact .refl _
  | forth d => exact d.passport
  | back d => exact d.passport.inv
  | trans _ _ u v => exact u.comp v

variable {I : Type} {U : UFrame I} {C : I → Scene L} {Z : ∀ i, Gadget (C i) M}
  {f} (e : Trip m p X U Z f r)
include e

theorem Trip.valid : Valid m p X :=
  let ⟨_,_,_,_,_,_,_,d,_⟩ := e
  d.valid.1

theorem Trip.crew : Venue.Crew U (fun i => (C i).sec m) :=
  let ⟨_,_,_,_,_,_,_,_,t,_⟩ := e
  t.right.source

theorem Trip.passport [BookLaw] :
    (A.sec m).Passport (mix U (fun i => (C i).sec m)) (.id _) r f := by
  obtain ⟨_,_,_,_,_,_,_,d,t,rfl,rfl⟩ := e
  have := t.left.staffed.finite
  exact d.passport.comp (.of_shows t.left.staffed.bench t.right.source.mix.bench
    (Route.enters_id _) (fun _ hz => t.run hz))

end OAI.NumberTheory.Langlands.LatticeModifications.BP
