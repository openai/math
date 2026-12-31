module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical

/-!
# Arithmetic station agendas

A sigil is a badge paired with its zoom (microscopic parameter). We index
the raw coefficient choices of a station by words on **all** sigils. Thus
the assignment itself can be given independently of the deck. This saves
casts and makes it easier to treat restriction, a change of gears, etc.

We distinguish:
* Literal compatibility of a coefficient cut with choices on proper
  subwords. `Script` uses an idempotent repair operation. (Example:
  meet with products of choices already made.)
* A countable agenda of tests at a word. The asymptotic condition
  applies in microscopic limits, i.e. at the deck epoch or that of a
  subdeck. `Agenda.OK` combines compatibility and the tests at all scales.

In terms of managing large raw coefficient systems, this interface is
standing on its head: for each finite preparation, we only have a countable
suite of tests; and for any *fixed* word of badges at a fixed design,
the condition is just that its sigils (varying with microscopic speeds)
pass each test asymptotically. Example: the tests of an agenda may be
parameterized by finitely many chambers and a compact tier, and as we
proceed down the agenda the tiers exhaust a space. "Pass one test" might
itself assert an estimate uniformly, or in an ensuing ultralimit after other
choices have been made (e.g. of a tuple of lags).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply

abbrev Sigil := Badge × ℕ
abbrev Sigils := Finset Sigil

def Badges.withZoom (A : Badges) (z : Badge → ℕ) : Sigils :=
  A.image fun b => (b, z b)

def Sigils.forget (a : Sigils) : Badges := a.image Prod.fst

namespace Badges

variable {A B : Badges} {z : Badge → ℕ}

@[simp] lemma mem_withZoom {b : Badge} {n : ℕ} :
    (b, n) ∈ A.withZoom z ↔ b ∈ A ∧ z b = n := by
  simp [withZoom]

@[simp] lemma empty_withZoom (z : Badge → ℕ) : withZoom ∅ z = ∅ :=
  Finset.image_empty _

lemma union_withZoom (A B : Badges) (z) :
    withZoom (A ∪ B) z = A.withZoom z ∪ B.withZoom z :=
  Finset.image_union _ _

lemma withZoom_mono (h : A ⊆ B) : A.withZoom z ⊆ B.withZoom z :=
  Finset.image_subset_image h

@[simp] lemma forget_withZoom (A : Badges) (z) : (A.withZoom z).forget = A := by
  unfold Sigils.forget withZoom
  rw [Finset.image_image]
  exact Finset.image_id

lemma withZoom_congr {z' : Badge → ℕ} (h : ∀ b ∈ A, z b = z' b) :
    A.withZoom z = A.withZoom z' :=
  Finset.image_congr fun b hb => Prod.ext rfl (h b hb)

end Badges

namespace Sigils

lemma forget_mono {a b : Sigils} (h : a ⊆ b) : a.forget ⊆ b.forget :=
  Finset.image_subset_image h

lemma withZoom_forget {a : Sigils} {A : Badges} {z : Badge → ℕ}
    (h : a ⊆ A.withZoom z) : a.forget.withZoom z = a := by
  unfold Badges.withZoom forget
  rw [Finset.image_image]
  convert Finset.image_id (s := a) using 1
  apply Finset.image_congr
  rintro ⟨b, n⟩ hb
  exact Prod.ext rfl (Badges.mem_withZoom.mp (h hb)).2

end Sigils

namespace Supply.Tray

def badgeZoom (T : Tray) (b : Badge) : ℕ := T.zoom b.lane

def sigils (T : Tray) : Sigils := T.badges.withZoom T.badgeZoom

end Supply.Tray

/-- The raw choice at every word; we have a way to adjust this entry relative
to prescribed entries at all proper subwords. Call the resulting choice
compatible (at that word).

`tie` only uses the proper subwords. -/
structure Script where
  entry : Sigils → Type
  [inh : ∀ w, Inhabited (entry w)]
  tie (w) : entry w → (∀ a, entry a) → entry w
  localize {w x y} (p) : (∀ a, a ⊂ w → x a = y a) → tie w p x = tie w p y
  twice (w p x) : tie w (tie w p x) x = tie w p x
  /-- There is no choice at the empty word. -/
  empty_unique (p x q y) : tie ∅ p x = tie ∅ q y

attribute [instance] Script.inh

abbrev Script.Plan (S : Script) := ∀ w, S.entry w

namespace Script.Plan

variable {S : Script}

def Aligned (x : S.Plan) (w : Sigils) : Prop := S.tie w (x w) x = x w

def On (x : S.Plan) (s : Sigils) : Prop := ∀ w, w ⊆ s → x.Aligned w

end Script.Plan

/-- Countable tests for each word (and just that word). -/
abbrev Agenda (S : Script) := ∀ w, S.entry w → ℕ → Prop


namespace Agenda

variable {I : Type} {S : I → Script} {U : UFrame I}

/-- Tests at one word in the microscopic limit. -/
def Pass (A : ∀ i, Agenda (S i)) (V : UFrame I) (w : I → Sigils)
    (p : ∀ i, (S i).entry (w i)) : Prop :=
  ∀ n, ∀ᶠ i in V.f, A i (w i) (p i) n

/-- The microscopic tests work: each word can pass; once subwords are passing
tests, we can tie to them without violating tests on the new entry.
The set of badges `P` is frozen here. -/
structure Works (A : ∀ i, Agenda (S i)) (V : UFrame I) (P : Badges)
    (z : I → Badge → ℕ) : Prop where
  pass (a : Badges) : a ⊆ P → ∃ p, Pass A V (fun i => a.withZoom (z i)) p
  after (a : Badges) (ha : a ⊆ P) (x : ∀ i, (S i).Plan)
      (hx : ∀ b : Badges, b ⊂ a →
        Pass A V (fun i => b.withZoom (z i)) (fun i => x i _)) (p) :
    Pass A V (fun i => a.withZoom (z i)) p →
      Pass A V (fun i => a.withZoom (z i))
        (fun i => (S i).tie _ (p i) (x i))

def Can (A : ∀ i, Agenda (S i)) (D : Deck U) : Prop :=
  ∀ E : Deck U, E ⊆ D → E.Nonempty → ∀ᶠ i in U.f,
    Works A (E.epoch.inn i) (E.tray i).badges (fun j => (E.tray j).badgeZoom)


def Checks (A : ∀ i, Agenda (S i)) (V : UFrame I) (s : I → Sigils)
    (x : ∀ i, (S i).Plan) : Prop :=
  ∀ n, ∀ᶠ i in V.f, ∀ w, w ⊆ s i → A i w (x i w) n

def Agree (D : Deck U) (x y : ∀ i, (S i).Plan) : Prop :=
  ∀ᶠ i in U.f, ∀ w, w ⊆ (D.tray i).sigils → x i w = y i w

/-- Definition of a station over a deck (arithmetic solution layer). -/
structure OK (A : ∀ i, Agenda (S i)) (D : Deck U) (x : ∀ i, (S i).Plan) : Prop where
  on : ∀ᶠ i in U.f, (x i).On (D.tray i).sigils
  checks (E : Deck U) : E ⊆ D → E.Nonempty → ∀ᶠ i in U.f,
    Checks A (E.epoch.inn i) (fun j => (E.tray j).sigils) x

end Agenda

end OAI.NumberTheory.Langlands.LatticeModifications

