module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Valid.StandStable
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.QuoteSync
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.RotateId
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Endorsing self-comparison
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

open DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory Wall.Ordnance.ChartBook
namespace Snap.Photo

variable (p₀ : a.Photo)

lemma compare_still : ∀ u v, p₀.compare p₀ .still u v → u = v := by
  rintro u v ⟨z,z',e,rfl,rfl⟩
  have : z = z' := eq_of_heq e.2
  rw [this]

lemma neighbor_still : p₀.Neighbor p₀ .still where
  slot := rfl
  jog := ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩
  face := le_rfl
  sub := le_rfl
  grows := .of_forall (fun _ => .refl _)
  marks _ _ _ t := ⟨t, 1, .of_forall fun _ => by rw [one_mul]⟩

variable [Serre.Available.{0}] [DayLaw] [BookLaw] [SealLaw]

variable {border : Legend.Patch l} {p₀} {N : ℕ → ℕ} (v : p₀.Visible border N)
  (u : p₀.Report N)

namespace Visible

include v u

lemma stable (n) : (p₀.bounty n).Stable (tariff (p₀.g.light N)) := by
  obtain ⟨_,age⟩ := v.age
  exact Stand.Valid.stable (fun {_} h => (u.sends _ h.ok).valid _)
    (age.lights n).ready (age.lights n).staffed

lemma page (w : p₀.Link p₀ .still) :
    p₀.Page N where
  toReport := u
  pays n := by
    obtain ⟨_,age⟩ := v.age
    have st := v.stable u n
    have adm := (age.sale n age (.self _ le_rfl rfl)).admit
    have z := (w.offer n n).delivers (age.lights n).ready (age.lights n).staffed
      (age.lights n).staffed st adm.points
    rw [Face.extendTo_self, show (b.run.years.stage U).next n p₀.g a.m p₀.g a.m = 𝟙 _
      from age.next_stationary n] at z
    have z' := Bounty.Duet.enlarge z p₀.compare_still
    refine ⟨st, fun X => ?_⟩
    intro d x y hx hy i j s e
    rw [one_mul]
    exact congrFun ((st.isCharge hy (j.eligible e)).collect_id.symm.trans (z' i j e)) X

end Visible
end Snap.Photo

variable [Serre.Available.{0}] [DayLaw] [BookLaw] [SealLaw]
    [Teller.AngleLaw] [Period.TillKit]

theorem Folio.ink {border : Legend.Patch l} (h : b.Folio border) :
    b.Ink border where
  page v := v.page (v.report h)
    (Snap.Photo.link v v (Snap.Photo.neighbor_still _) (.self _ le_rfl rfl) h)
  link v v' g k := Snap.Photo.link v v' g k h

end Album

open DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

omit [GenericKit] in
theorem PrintLaw.build [DayLaw] [BookLaw] [SealLaw] [Teller.AngleLaw] [Period.TillKit] :
    PrintLaw where
  ink := Album.Folio.ink

end OAI.NumberTheory.Langlands.LatticeModifications.Author
