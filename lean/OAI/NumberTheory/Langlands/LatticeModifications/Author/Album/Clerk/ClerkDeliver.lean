module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Transport jogs in the resized layout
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

namespace Album.Clerk

open Wall.Ordnance.ChartBook _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG

variable [Serre.Available.{0}] [BookLaw] [SealLaw] [DayLaw]
  {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo} {J : S.Jog}
  {border : Legend.Patch l} {N : ℕ → ℕ} {r : ℝ} {c : Seal.Mode}
  {y : b.run.years.Layouts}

theorem delivers (h : b.Clerk border)
    (v : p₀.Visible border N) (v' : p₁.Visible border N)
    (t : (b.run.years.resize y).Grown U b.run.buttons N p₀.g a.m)
    (t' : (b.run.years.resize y).Grown U b.run.buttons N p₁.g a'.m)
    (g : p₀.Neighbor p₁ J)
    (k : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r)
    (e : ((b.run.years.resize y).stage U).Admits c p₀.g p₁.g a'.m) :
    (p₀.salary y c).Delivers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g) (p₁.salary y c)
      ((b.run.years.resize y).next U c p₀.g a.m p₁.g a'.m) r :=
  let m := Theme.Show.Admission.mk (t.choose_spec.sale c t'.choose_spec k) e
  ((h.link v v' t t' g k).offer c c).delivers m.source.ready m.source.staffed
    m.target.staffed ((h.salaried v' t').pays c).toStable m.points

end Album.Clerk

end OAI.NumberTheory.Langlands.LatticeModifications.Author
