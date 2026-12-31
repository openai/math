module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Wage through horizontal points
-/

@[expose] public section
noncomputable section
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
  {D : Vox R p C} {x : Tape P D}

namespace Album

variable {b : Album x U}

variable {a a' : b.Snap}

namespace Ink

open Wall.Ordnance.ChartBook _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab DG

variable [Serre.Available.{0}] [BookLaw] [SealLaw] [DayLaw]
    {p₀ : a.Photo} {p₁ : a'.Photo} {J : S.Jog}
    {border : Legend.Patch l} {N : ℕ → ℕ} {r : ℝ} {c : Seal.Mode}

theorem delivers (h : b.Ink border)
    (v : p₀.Visible border N) (v' : p₁.Visible border N) (g : p₀.Neighbor p₁ J)
    (k : Theme.Records.Augment U p₀.g a.m p₁.g a'.m r)
    (e : (b.run.years.stage U).Admits c p₀.g p₁.g a'.m) :
    (p₀.bounty c).Delivers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g) (p₁.bounty c)
      (b.run.years.next U c p₀.g a.m p₁.g a'.m) r := by
  obtain ⟨_,age⟩ := v.age
  obtain ⟨_,age'⟩ := v'.age
  have m := Theme.Show.Admission.mk (age.sale c age' k) e
  exact ((h.link v v' g k).offer c c).delivers m.source.ready m.source.staffed
    m.target.staffed ((h.page v').pays c).toStable m.points

end Ink
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
