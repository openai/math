module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Gates.CabinChamber

import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg

/-!
# Concourse

Availability of airports for actual posing, even on all active rigs.
Legs as flights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open CategoryTheory.Langlands

open Supply Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Lander Snap
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {border : Legend.Patch l} {b : Album x U}
    {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

abbrev Snap.Photo.gates (p₀ : a.Photo) : p₀.stage.book.Gates U b.run.wide a.m :=
  p₀.deposit

variable [LocalCore C] [SemTensor C] [TailTensor C] [U.CI]

namespace Enlisted
variable (h : b.Enlisted border)
include h

theorem liftOff
    (hp : p₀.Admitted border) (hp' : p₁.Admitted border) {J : S.Jog} {r : ℝ}
    (jog : J.Runs p₀.g a.t a'.t p₀.j) (sub : a.d ⊆ a'.d)
    (rate : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r)
    {X Y} {hx : p₀.stage.book.shelf.Active X} {hy : p₁.stage.book.shelf.Active Y}
    (j : (p₀.stage.book.quote X hx).Leg (p₁.stage.book.quote Y hy)
      (p₀.compare p₁ J) (p₀.g.extendTo p₁.g)) :
    (p₀.deposit X).LiftOff (p₁.deposit Y) j.map r :=
  ⟨h.angle hp hp' jog sub rate (.refl _) j,rate⟩

theorem local_liftOff (hp : p₀.Admitted border)
    {X Y} {hx : p₀.stage.book.shelf.Active X} {hy : p₀.stage.book.shelf.Active Y}
    (i : (p₀.stage.book.quote X hx).Leg (p₀.stage.book.quote Y hy) Eq LinearMap.id) :
    (p₀.deposit X).LiftOff (p₀.deposit Y) i.map 1 := by
  have jog : (FieldSetup.Jog.still (S := S)).Runs p₀.g a.t a.t p₀.j :=
    ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩
  refine h.liftOff hp hp jog le_rfl (.self _ le_rfl rfl) (hx := hx) (hy := hy)
    { i with
      base := i.base.trans (Face.extendTo_self _).symm
      run := fun hc hd e => i.run hc hd ?_ }
  obtain ⟨z,z',e,rfl,rfl⟩ := e
  rw [eq_of_heq e.2]

variable [Serre.Available.{0}] [PrintLaw]

theorem linked (hp : p₀.Admitted border) :
    p₀.gates.Linked b.run.buttons (fun _ => S.clock.totalDim) where
  at_gate hx := ⟨(h.page hp).fits _ hx.ok,h.local_liftOff hp (hx := hx) (.refl _)⟩
  lift i := h.local_liftOff hp i.leg

end Enlisted

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
