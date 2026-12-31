module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Clerk.ClerkDeliver
import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintProof
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.RotateId

/-!
# Salary duet
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U}

namespace Album

open Wall.Ordnance.ChartBook _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory

variable [Serre.Available.{0}]
variable {a : b.Snap} (p₀ : a.Photo) {v : ℕ → S.QuakeShape} (t : Terrain l v)
    {A : Forecourt l} (z : A.Stage p₀.g)

/-- A second photo, changing the terrain and stage. -/
abbrev Snap.Photo.versus : ({a with y := v, t := t} : b.Snap).Photo :=
  ⟨p₀.j,p₀.g,A,z⟩

variable [BookLaw] [SealLaw] [DayLaw]
    {J : S.Jog} {border : Legend.Patch l} {N : ℕ → ℕ}
    {y : b.run.years.Layouts}

/-- Comparing salary stamps across terrains at one layout. -/
theorem Clerk.duet (h : b.Clerk border) (V : p₀.Visible border N)
    (V' : (p₀.versus t z).Visible border N)
    (r : J.Runs p₀.g a.t t p₀.j)
    (g : (b.run.years.resize y).Grown U b.run.buttons N p₀.g a.m)
    (n : Seal.Mode) :
    Bounty.Duet (p₀.compare (p₀.versus t z) J) LinearMap.id
      (p₀.salary y n) ((p₀.versus t z).salary y n) Eq := by
  have nb : p₀.Neighbor (p₀.versus t z) J := by
    have e := p₀.neighbor_still
    exact ⟨rfl,r,e.face,e.sub,e.grows,e.marks⟩
  have d : (p₀.salary y n).Delivers (p₀.compare (p₀.versus t z) J)
      (p₀.g.extendTo p₀.g) ((p₀.versus t z).salary y n)
      ((b.run.years.resize y).next U n p₀.g a.m p₀.g a.m) 1 :=
    h.delivers V V' g g nb (.self _ le_rfl rfl) (Theme.Show.admits_here ..)
  rw [Face.extendTo_self,g.choose_spec.next_stationary n] at d
  intro _ _ _ _ e i j _ hs
  exact ((((h.salaried V' g).pays n).toStable.refl e (j.eligible hs)).symm).trans (d i j hs)

end Album

end OAI.NumberTheory.Langlands.LatticeModifications.Author
