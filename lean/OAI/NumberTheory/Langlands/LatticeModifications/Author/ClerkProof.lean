module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ResizeBudget
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Valid.StandStable
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.QuoteSync
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.RotateId
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Transport the visible-photo certificate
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

open DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory Wall.Ordnance.ChartBook Emission

variable [DayLaw] [BookLaw] [SealLaw] [Teller.AngleLaw] [PrintLaw]

namespace Album

variable [Serre.Available.{0}]

namespace Snap.Photo

variable {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo} {y : b.run.years.Layouts}
  {border : Legend.Patch l} {N : ℕ → ℕ}
  (w : b.Folio border) (v : p₀.Visible border N)
  (g : (b.run.years.resize y).Grown U b.run.buttons N p₀.g a.m)
include w v g

omit [DayLaw] [BookLaw] [SealLaw] [Teller.AngleLaw] in
private lemma gets (X) (ok : p₀.stage.book.ok X) :
    (p₀.salaryDeposit y X).Fits b.run.buttons N :=
  moveFits (D := p₀.deposit X) (a := b.run.years.asWorn) (((PrintLaw.ink w).page v).fits X ok) g

omit [DayLaw] [BookLaw] [SealLaw] in
private lemma linked {J : S.Jog} {r}
    (v' : p₁.Visible border N)
    (g' : (b.run.years.resize y).Grown U b.run.buttons N p₁.g a'.m)
    (e : p₀.Neighbor p₁ J)
    (k : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r) :
    p₀.SalaryLink p₁ y J where
  offer m n := by
    intro d X Y hx hy i j s e'
    have θ := angle v v' e k w i j
    have θ' : Teller.Angle (p₀.salaryDeposit y X) (p₁.salaryDeposit y Y) i.map j.map :=
      ⟨θ.center,θ.left,θ.right,θ.growth,θ.sync⟩
    exact θ'.compares (gets w v g X hx.ok) (gets w v' g' Y hy.ok) m n s e'

private lemma hires :
    p₀.Salaried y N where
  fits := gets w v g
  sends X ok := (gets w v g X ok).sends
  pays n := by
    have self : Theme.Records.Augment U p₀.g a.m p₀.g a.m 1 :=
      .self _ le_rfl rfl
    have j := (linked w v g v g (neighbor_still p₀) self).offer n n
    obtain ⟨_,age⟩ := (id g)
    have light := age.lights n
    have st : (p₀.salary y n).Stable (tariff (p₀.g.light N)) :=
      Stand.Valid.stable (fun {_} h => (gets w v g _ h.ok).sends.valid _)
        light.ready light.staffed
    have z := j.delivers light.ready light.staffed light.staffed st
      (age.sale n age self).admit.points
    rw [Face.extendTo_self,
      show ((b.run.years.resize y).stage U).next n p₀.g a.m p₀.g a.m = 𝟙 _
      from age.next_stationary n] at z
    exact st.pays_self (Bounty.Duet.enlarge z p₀.compare_still)

end Snap.Photo
end Album

variable [ResizeWageLaw]

omit [GenericKit] in
theorem ClerkLaw.build : ClerkLaw where
  clerk w := {
    salaried := fun v g => Album.Snap.Photo.hires w v g
    link := fun v v' g g' => Album.Snap.Photo.linked w v g v' g'
    carries := fun {_ p _ _ _} v e c {X} h {_} g =>
      e.carry (p.deposit X) (Album.Snap.Photo.gets w v e.src X h.ok) c g
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Author
