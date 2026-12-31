module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spots
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Filler

/-!
# Annual albums

The booth at each width determines a salary fountain.
Only used at widths at least one; filled arbitrarily otherwise.
-/

@[expose] public noncomputable section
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

variable {H : Fleet R p} (o : x.Slot H)

abbrev glass (h : 1 ≤ w) (A : B.Stage c) (t : Terrain l y) (u : Deck frame)
    (m : (s.theme Index).Records) (j : ℕ) : (o.snap h t u m).Photo :=
  ⟨j,c,B,A⟩

variable [Serre.Available.{0}]

/-- Read at the sum of slot labels (for a single slot, just its label). -/
def stand (A : B.Stage c) (t : Terrain l y) (w : ℝ) (u : Deck frame)
    (m : (s.theme Index).Records) :
    A.book.Stand ((P.film.years fun _ => w).scene frame c m) :=
  if h : 1 ≤ w then (o.glass h A t u m (c.slots.sum id)).stand
  else (o.glass le_rfl A t u m 0).stand.filler _

lemma stand_eq (A : B.Stage c) (t : Terrain l y) (h : 1 ≤ w) (u : Deck frame)
    (m : (s.theme Index).Records) {j : ℕ} (e : c.slots = {j}) :
    o.stand A t w u m = (o.glass h A t u m j).stand := by
  rw [stand,dite_eq_left h,e,Finset.sum_singleton,id_eq]

abbrev fountain (M : Seal.Mode) : P.film.Fountain (bareDepot K M) where
  spring A _ t w u m := (o.stand A t w u m).bounty M

lemma spring (M : Seal.Mode) (A : B.Stage c) (t : Terrain l y) (h : 1 ≤ w)
    (u : Deck frame) (m : (s.theme Index).Records) {j : ℕ} (e : c.slots = {j}) :
    (o.fountain M).spring A t w u m = (o.glass h A t u m j).bounty M :=
  congrArg (·.bounty M) (o.stand_eq A t h u m e)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot
