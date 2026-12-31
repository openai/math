module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Peeking
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pattern

/-!
# Scripts

Apply a peek (usually a double frame gate), then a pattern. Use this
to name scores on the calendar stage. On the core registers, also name
the hot observations (using the complementary read in high orientation).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)

variable {ι n κ : Type} [Fintype ι] [Fintype n]

abbrev patterns (n : Type) := ∀ a : c.Pane, Pattern (c.W a) υ n

structure Script (ι n : Type) [Fintype ι] where
  slot : n ↪ ι
  pat : c.patterns n
  peek : c.Peek ι

abbrev Heart (ι : Type) [Fintype ι] (a : c.Pane) := Core (c.W a) υ ι

def jack (ι : Type) [Fintype ι] (a : c.Pane) :
    Port (c.Heart ι a) ((c.d a.1).Lab ι) :=
  (c.d a.1).p.prod (.refl _)

namespace Script

variable {c} (q : c.Script ι n)

def turn (a : c.Pane) : Port (c.Heart ι a) (c.Heart ι a) :=
  plug _ (q.peek a).symm.port

def main (b : Ori) (a : c.Pane) : Port (GroupLab (c.W a) n) (c.Heart ι a) :=
  ((q.pat a).main b q.slot).trans (q.turn a)

def back (a : c.Pane) :
    Port (WordLab (Pattern.Leftover (c.W a) υ ι q.slot)) (c.Heart ι a) :=
  ((q.pat a).back q.slot).trans (q.turn a)


theorem back_iff (a : c.Pane) (x y : c.Heart ι a) :
    (q.back a).get x = (q.back a).get y ↔ (q.main .high a).Orbit x y := by
  rw [back, Port.get_trans, Port.get_trans, Pattern.back_iff, main, Port.orbit_trans]
  have : (q.turn a).Orbit x y := by simp [turn, plug]
  rw [and_iff_right this]

def score (b : Ori) (a : c.Pane) : (c.d a.1).S.Flag ((c.d a.1).Lab ι) :=
  (c.d a.1).S.run (c.jack ι a) ((c.d a.1).C.tag (q.main b a) (pole (c.W a) b))

def film (b : Ori) : c.Film ι :=
  fun i ↦ (c.d i).T.draw (fun j ↦ q.score b ⟨i,j⟩)

end Script

abbrev PulseInput (ι : Type) [Fintype ι] := ∀ a, ℕ → c.Heart ι a

def heard (x : c.PulseInput ι) : c.FieldCell ι :=
  (c.payload (fun a t ↦ (x a t).1),
   c.payload (fun a t ↦ (x a t).2.1),
   c.payload (fun a t ↦ (x a t).2.2))

namespace Script

variable {c} (q : c.Script ι n)

def Quiet (b : Ori) (x y : c.PulseInput ι) : Prop :=
  match b with
  | .low => c.Small (fun a t ↦ (q.main .low a).get (x a t) - (q.main .low a).get (y a t))
  | .high => c.Small (fun a t ↦ (q.back a).get (x a t) - (q.back a).get (y a t))

end Script


variable [Fact c.Valid] [Thermal] [Fintype κ]

/-- Interpretation of the pattern as a list of markers. -/
def Voices (R : c.Keys κ) (b : Ori) (P : c.patterns n) (m : n → c.Mark κ) : Prop :=
  match b with
  | .low => ∀ y : c.Bundle υ,
      c.payload (fun a t ↦ (P a).low (y a t)) =
        fun j ↦ c.listen R (m j) (c.payload y)
  | .high => ∀ t : c.Bundle n,
      c.payload (fun a k ↦ (P a).high (t a k)) =
        ∑ j, c.speak R (m j) (c.payload t j)

namespace Script

variable {c} (q : c.Script ι n)

def Means (R : c.Keys κ) (b : Ori) (p : n → c.Pin κ ι) : Prop :=
  ∀ x y, q.Quiet b x y ↔ c.Silence R b p (c.heard x - c.heard y)

open scoped Matrix.Module

variable [DecidableEq ι] {R : c.Keys κ} {F : Sail c.all ι} {m : n → c.Mark κ}

private theorem low_eq (hv : c.Voices R .low q.pat m) (hp : c.Sees q.peek F)
    (x : c.PulseInput ι) (j : n) :
    c.payload (fun a t ↦ (q.main .low a).get (x a t)) j =
      (F.val • (c.heard x).2.1) (q.slot j) + c.listen R (m j) (c.heard x).1 := by
  let z (a : c.Pane) t := (x a t).2.1
  let w (a : c.Pane) t := (x a t).2.2
  have he := congrFun (hv (fun a t ↦ (x a t).1)) j
  rw [heard]
  dsimp only
  rw [← he, ← (hp z w).1]
  simp only [main, payload_apply, Port.get_trans, Pattern.get_low]
  rw [← map_add]
  rfl

private theorem high_eq (hv : c.Voices R .high q.pat m) (hp : c.Sees q.peek F)
    (x : c.PulseInput ι) :
    let f (a : c.Pane) t := (q.back a).get (x a t)
    let y := (c.heard x).1
    let z := F.val • (c.heard x).2.1
    let w := F⁻¹.val • (c.heard x).2.2
    c.payload (fun a t ↦ (f a t).1) = y - ∑ j, c.speak R (m j) (z (q.slot j)) ∧
    c.payload (fun a t ↦ (f a t).2.1) = (fun i ↦ z i.val) ∧
    c.payload (fun a t ↦ (f a t).2.2) = w := by
  obtain ⟨hz,hw⟩ := hp (fun a t ↦ (x a t).2.1) (fun a t ↦ (x a t).2.2)
  simp only [heard, ← hz, ← hw, back, Port.get_trans, Pattern.get_back]
  refine ⟨?_,rfl,rfl⟩
  let t : c.Bundle n := fun a i ↦ (bank (c.W a) q.slot).get (q.peek a (x a i).2)
  have ht (j : n) :
      c.payload t j = c.payload (fun a i ↦ (q.peek a (x a i).2).1) (q.slot j) := by
    simp only [t, payload_apply, Pattern.get_bank]
  simp only [Prod.mk.eta]
  simp_rw [← ht]
  rw [← hv t, ← map_sub]
  rfl

omit [Fact c.Valid] [Thermal] [DecidableEq ι] [Fintype n] in
private theorem small_leftover (e : n ↪ ι)
    (f g : ∀ a : c.Pane, ℕ → Pattern.Leftover (c.W a) υ ι e) :
    c.Small (fun a t ↦ f a t - g a t) ↔
      c.payload (fun a t ↦ (f a t).1) = c.payload (fun a t ↦ (g a t).1) ∧
      c.payload (fun a t ↦ (f a t).2.1) = c.payload (fun a t ↦ (g a t).2.1) ∧
      c.payload (fun a t ↦ (f a t).2.2) = c.payload (fun a t ↦ (g a t).2.2) := by
  classical
  let : Fintype (Pattern.Rest e) := Fintype.ofFinite _
  rw [payload_eq, payload_eq, payload_eq]
  exact ⟨fun h ↦ ⟨h.map (fun _ p ↦ p.1), h.map (fun _ p ↦ p.2.1), h.map (fun _ p ↦ p.2.2)⟩,
    fun h ↦ h.1.pair (h.2.1.pair h.2.2)⟩

theorem means_pin (b : Ori) (hv : c.Voices R b q.pat m) (hp : c.Sees q.peek F) :
    q.Means R b (c.pin b F q.slot m) := by
  intro x y
  cases b with
  | low =>
    rw [Quiet, ← payload_eq, funext_iff, pin_low_silent]
    apply forall_congr'
    intro j
    rw [q.low_eq hv hp, q.low_eq hv hp, Prod.snd_sub, Prod.fst_sub, smul_sub, Pi.sub_apply,
        Prod.fst_sub, map_sub, sub_add_sub_comm, sub_eq_zero]
  | high =>
    obtain ⟨a,b,d⟩ := q.high_eq hv hp x
    obtain ⟨a',b',d'⟩ := q.high_eq hv hp y
    rw [Quiet, small_leftover q.slot (fun a t ↦ (q.back a).get (x a t))
      (fun a t ↦ (q.back a).get (y a t)), a,b,d,a',b',d', pin_high_silent]
    simp only [Prod.fst_sub, Prod.snd_sub, smul_sub, Pi.sub_apply, sub_eq_zero, map_sub,
      Finset.sum_sub_distrib]
    rw [sub_eq_sub_iff_sub_eq_sub]
    rw [and_comm]
    constructor
    · rintro ⟨⟨h,g⟩,e⟩
      exact ⟨g, fun i hi ↦ congrFun h ⟨i,hi⟩, e⟩
    · rintro ⟨g,h,e⟩
      exact ⟨⟨funext (fun i ↦ h _ i.property), g⟩, e⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
