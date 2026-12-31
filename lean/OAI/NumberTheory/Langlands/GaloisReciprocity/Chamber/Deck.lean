module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Chip
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Chord
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tune
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pen
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rates
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.PenLength

/-!
# Hidden and marker readouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Table

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  (b : Rig U R ι)

namespace Rig

def back : b.Pick := ⟨_, fun _ _ => .left _ _⟩

lemma tag_back (t) : b.back.tag t = b.hidden t := rfl

variable {α : I → Alphabet} (p : ∀ i, Port (α i) (b i).Mkr)

def front : b.Pick := ⟨α, fun i _ => (p i).trans (.right _ _)⟩

lemma tag_front (t) :
    (b.front p).tag t = b.marker (fun i => (b i).T.tag (p i) t) :=
  funext fun i => funext fun _ => ((b i).T.run_tag ..).symm

lemma apart_back_front : b.back.Apart (b.front p) := fun _ _ _ _ _ => rfl

def coord [DecidableEq ι] (j : ι) : b.Pick := b.front (fun i => (b i).g.coord j)

lemma tag_coord [DecidableEq ι] (j t) : (b.coord j).tag t = b.axis j t :=
  b.tag_front ..

variable [Finite R] {B : Alphabet}

/-- Marker block. -/
def axes (s : Set ι) : b.Pick := b.front (fun i => (b i).g.axes s)

/-- Marker readout of the same port on each chip. -/
def deck (p : Port B (Tray R ι)) : b.Pick :=
  b.front (fun i => (b i).g.badge p)

lemma tag_axes (s : Set ι) (t) :
    (b.axes s).tag t = (b.deck (Port.slots (fun _ => Bead R) s)).tag t := by
  simp only [axes, deck, tag_front, Thermal.tag_axes]

lemma same_deck (p : Port B (Tray R ι)) (i s x y) :
    (b.deck p).Same i s x y ↔
      ∀ j, p.get ((b i).g.chip x.2 j) = p.get ((b i).g.chip y.2 j) :=
  funext_iff

lemma sub_deck_axes {p : Port B (Tray R ι)} {s} (h : p.Inside s) :
    (b.deck p).Sub (b.axes s) := by
  intro i _
  obtain ⟨q,e⟩ := (b i).g.badge_inside h
  exact ⟨q, by simp [deck, front, e, axes, DigitPack.axes, Port.trans_assoc]⟩

lemma apart_deck {C} {p : Port B (Tray R ι)} {q : Port C _} (h : p.Apart q) :
    (b.deck p).Apart (b.deck q) :=
  fun i _ => ((b i).g.badge_apart h).post _

lemma off_deck {C} {p : Port B (Tray R ι)} {q : Port C _} (h : p.Off q) :
    (b.deck p).Off (b.deck q) :=
  fun i _ => ((b i).g.badge_off h).post _

variable {b} {r : ℝ}

omit [Finite R] in
lemma Rates.coord (h : b.Rates r) [DecidableEq ι] (j) : (b.coord j).Rate 1 :=
  h.marker

omit [Finite R] in
lemma Rates.axes (h : b.Rates r) (s : Set ι) :
    (b.axes s).Rate (Nat.card s) := by
  have e : (b.axes s).mass = fun i => (Nat.card s : ℝ) * (b i).markerRate := by
    funext i
    change _ * Real.log (Nat.card (s → (b i).g.S)) = _
    rw [Nat.card_fun, Nat.cast_pow, Real.log_pow, Bank.markerRate]
    ring
  rw [Pick.Rate, e]
  simpa only [mul_one] using h.marker.const_mul (Nat.card s : ℝ)

lemma Rates.deck [Nontrivial R] (h : b.Rates r) (p : Port B (Tray R ι)) :
    (b.deck p).Rate (nlen R B) := by
  have e : (b.deck p).mass = fun i => nlen R B * (b i).markerRate := by
    funext i
    change _ * Real.log (Nat.card (Fin (b i).g.D → B)) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, Bank.markerRate,
        nlen, (b i).g.card, Nat.cast_pow, Real.log_pow]
    field_simp [(log_card_pos R).ne']
  rw [Pick.Rate, e]
  simpa only [mul_one] using h.marker.const_mul (nlen R B)

end Rig

namespace Voice.Tuned

variable {b} [Finite R] {r : ℝ}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable (h : V.Tuned r)
include h

lemma back (o : V.Hidden) : V.Sworn b.back r :=
  ⟨h.rates.hidden, V.ok_hidden _, V.ok_hidden _, congrArg Score2.toScore o⟩

lemma front {α : I → Alphabet} (p : ∀ i, Port (α i) (b i).Mkr) {v}
    (hp : (b.front p).Rate v)
    (safe : ∀ i, ((b i).T.tag (p i) 1).pair (b i).bath +
      ((b i).T.tag (p i) (-1)).pair (b i).bath = 0) :
    V.Sworn (b.front p) v := by
  refine ⟨hp, V.ok_const (fun _ _ _ => rfl), V.ok_const (fun _ _ _ => rfl), ?_⟩
  have g := hp.gauss 1
  have k := hp.gauss (-1)
  unfold read
  rw [b.tag_front] at g k
  rw [b.tag_front, b.tag_front]
  have e := h.safe g k (.of_forall fun i => ⟨by simp [Thermal.add_tag], safe i⟩)
  exact congrArg Score2.toScore e

lemma coord [DecidableEq ι] (j) : V.Sworn (b.coord j) 1 :=
  h.front _ (h.rates.coord j) (fun _ => Thermal.safe_coord ..)

lemma axes (s : Set ι) : V.Sworn (b.axes s) (Nat.card s) := by
  refine h.front _ (h.rates.axes s) ?_
  intro i
  rw [← Thermal.tag_axes, ← Thermal.tag_axes _ _ s (-1)]
  exact Thermal.safe_badge ..

lemma deck [Nontrivial R] {B} (p : Port B (Tray R ι)) :
    V.Sworn (b.deck p) (nlen R B) :=
  h.front _ (h.rates.deck p) (fun _ => Thermal.safe_badge ..)

end Voice.Tuned

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
