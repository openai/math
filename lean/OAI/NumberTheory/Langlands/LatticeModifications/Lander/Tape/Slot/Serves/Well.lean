module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot.Flock
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! # Spray the well at every eligible hourly booth -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot

open Author Rush Supply Emission _root_.Filter Custodian Wall
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {K : Ac.{0}} [Tensor K] {N : Costumer K} {s : Script} {P : Plate l N s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {B B' : Forecourt l} {c c' : Face} {w : ℝ}

variable [Serre.Available.{0}] {H : Fleet R p}
    {border : Legend.Patch l}
    {o : x.Slot H}
    {A : B.Stage c} {t : Terrain l y} {j : ℕ}

open Film Fountain _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Serves

open CategoryTheory.Langlands

variable (v : o.Serves border)
include v

private lemma snag (a : Source border A t j) (h : 1 ≤ w) :
    (o.glass h A t {(P.film.pad c t).card} (P.film.pad c t).data j).Issued border := by
  have np : c.Nonempty := Finset.image_nonempty (f := Prod.fst) |>.mp <| by
    change c.slots.Nonempty
    rw [a.active.slots]
    exact Finset.singleton_nonempty _
  exact v.issue (v.evergreen.spots np le_rfl a.fits) a.active

private lemma basin {u m} (a : Well P.film border A t j u m) (h : 1 ≤ w) :
    (o.glass h A t u m j).Issued border :=
  v.issue ⟨a.2.2.1,a.2.1,a.2.2.2⟩ a.1.active

lemma pays (M : Seal.Mode) :
    (o.fountain M).Pays border (fun c => tariff (c.light fun _ => g.clock.totalDim)) where
  spray a h := by
    rw [Fountain.spray, o.spring _ _ _ h _ _ a.active.slots]
    exact (v.snag a h).pays _
  spring a h := by
    rw [o.spring _ _ _ h _ _ a.1.active.slots]
    exact (v.basin a h).pays _

variable [LocalCore C] [SemTensor C] [TailTensor C]
variable [Period.TillKit]
variable [BareLaw] [DayLaw] [BookLaw] [Price.InitialAPI] [SealLaw] [VigilAPI] [AlbumLaw]

lemma annual (mail : x.Mailbox H border) (M : Seal.Mode) :
    (o.fountain M).Annual border where
  toQuiet := glass_quiet mail (v.pays M) (fun h _ _ _ _ _ _ a => (v.snag a h).visible)
  pays := ⟨_,v.pays M⟩
  offers a b h sub aug jog := by
    rw [o.spring _ _ _ h _ _ a.1.active.slots, o.spring _ _ _ h _ _ b.1.active.slots]
    exact ((v.year h).transfer (v.basin a h).admitted (v.basin b h).admitted jog sub aug).offer M M
  delivers a b h sub aug jog := by
    rw [o.spring _ _ _ h _ _ a.1.active.slots, o.spring _ _ _ h _ _ b.1.active.slots]
    have d := ((v.year h).transfer (v.basin a h).admitted (v.basin b h).admitted jog sub aug).delivers M
      (((o.booth h).run.years.stage frame).admits_here ..)
    rw [← Face.extendTo_self]
    exact d

end Serves
end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot
