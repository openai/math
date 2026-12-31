module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Roll

/-!
# Copies of accounts

A deck can be enlarged. If the old accounts are unchanged each year
(in some ultrafilter), then any award on a copy of an old register
still computes as before. Here we use the *same* gear and shelf.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open Custodian Epic Mirror Filter
open scoped Ac

/-- Agreement at possibly different inputs of a dependent type (keep track
of the inputs as well). -/
inductive Same {α : Sort*} (β : α → Sort*) {a : α} (x : β a) :
    {b : α} → β b → Prop
  | rfl : Same β x x

namespace Same

variable {α : Sort*} {β : α → Sort*} {a b c : α} {x : β a} {y : β b} {z : β c}

lemma src (h : Same β x y) : a = b := by cases h; rfl
lemma symm (h : Same β x y) : Same β y x := by cases h; exact .rfl
lemma trans (h : Same β x y) (g : Same β y z) : Same β x z := by cases h; exact g
lemma eq {y : β a} (h : Same β x y) : x = y := by cases h; rfl
lemma iff_heq : Same β x y ↔ a = b ∧ HEq x y := by
  constructor
  · intro h; cases h; exact ⟨Eq.refl _,.refl _⟩
  · rintro ⟨rfl,h⟩; cases eq_of_heq h; exact .rfl

lemma transport (x : β a) (e : a = b) : ∃ y : β b, Same β x y := by
  subst b; exact ⟨_,.rfl⟩

end Same

lemma same_ae {I : Type*} {α : I → Sort*} (β : ∀ i, α i → Sort*)
    {a b : ∀ i, α i} [∀ i, Nonempty (β i (b i))]
    (x : ∀ i, β i (a i)) {f : Filter I} (h : ∀ᶠ i in f, a i = b i) :
    ∃ y : ∀ i, β i (b i), ∀ᶠ i in f, Same (β i) (x i) (y i) :=
  ⟨fun _ => Classical.epsilon _, h.mono fun _ hi =>
    Classical.epsilon_spec (Same.transport _ hi)⟩


namespace Same

variable {g : Gear} {X Y : g.N} {S : Type*} {p : Account g S X} {q : Account g S Y}
variable (h : Same (Account g S) p q)

lemma tenant {F : g.N} {L : Shelf g.c}
    {u : Spigot X} {v : Spigot Y} (e : Same Spigot u v)
    {s : g.c.Cut (X ⊗ₒ F)} {t : g.c.Cut (Y ⊗ₒ F)} (e' : Same g.c.Cut s t) :
    Tenant L F s u → Tenant L F t v := by
  cases e; rw [← e'.eq]; exact id

include h

lemma ambient : p.amb = q.amb := by cases h; rfl

lemma account_wr (Z : g.N) : Same (Account g S) (p.wr Z) (q.wr Z) := by
  cases h; exact .rfl

lemma pre {A : g.c.Cut X} {B : g.c.Cut Y} (e : Same g.c.Cut A B) :
    Same g.c.Cut (p.pre A) (q.pre B) := by
  cases h; cases e; exact .rfl

lemma bill {A B} (n) (e : Same g.c.Cut A B) (ε : ℝ)
    {a : S → ℝ} (s : ∀ x ∈ p.stall.tier n,
      gap A (p.stall.bill a x) ≤ ε * (p.stall.width * p.stall.mass)) :
    ∀ y ∈ q.stall.tier n, gap B (q.stall.bill a y) ≤ ε * (q.stall.width * q.stall.mass) := by
  cases h; cases e; exact s

lemma cost {A A' : g.c.Cut p.amb} {B B' : g.c.Cut q.amb}
    (e : Same g.c.Cut A B) (e' : Same g.c.Cut A' B') :
    gap A A' / p.stall.cash = gap B B' / q.stall.cash := by
  cases h; cases e; cases e'; rfl

end Same


variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y : Wire g} {S : Type*}

abbrev Alike (U : UFrame I) (A : Plate g X) (B : Plate g Y) :=
  ∀ᶠ i in U.f, Same (g i).c.Cut (A i) (B i)

def Copies (p : Register U g S X) (q : Register U g S Y) : Prop :=
  ∀ᶠ i in U.f, Same (Account (g i) S) (p.acct i) (q.acct i)

namespace Copies

variable {p : Register U g S X} {q : Register U g S Y} {a : S → ℝ}
variable (h : Copies p q)
include h

lemma symm : Copies q p := h.mono fun _ => Same.symm

lemma page : ∀ᶠ i in U.f, X i = Y i := h.mono fun _ => Same.src

lemma ambient : ∀ᶠ i in U.f, p.amb i = q.amb i := h.mono fun _ => Same.ambient

lemma wr (F) : Copies (p.wr F) (q.wr F) :=
  h.mono fun _ e => e.account_wr _

lemma pre {A : Plate g X} {B : Plate g Y} (e : Alike U A B) :
    Alike U (p.pre A) (q.pre B) :=
  (h.and e).mono fun _ e => Same.pre e.1 e.2

lemma pays {A B} (e : Alike U A B) (s : p.crate.Pays a A) : q.crate.Pays a B := by
  intro n ε he
  filter_upwards [h,e,s n ε he] with i hi ei si
  exact hi.bill n ei ε si

lemma below {A A' B B'} (e : Alike U A B) (e' : Alike U A' B')
    (s : p.crate.Below A A') : q.crate.Below B B' :=
  Tendsto.congr' (((h.and e).and e').mono fun _ hi => Same.cost hi.1.1 hi.1.2 hi.2) s

lemma full {A B} (e : Alike U A B) (s : p.Full a A) : q.Full a B := by
  refine ⟨h.pays (h.pre e) s.1, fun B' t => ?_⟩
  obtain ⟨A',e'⟩ := same_ae (fun i => (g i).c.Cut) B' h.symm.ambient
  exact h.below (e'.mono fun _ => Same.symm) (h.pre e)
    (s.2 A' (h.symm.pays e' t))

lemma funded {u : Move X} {v : Move Y} (e : ∀ᶠ i in U.f, Same Spigot (u i) (v i))
    {L F} (s : Funded p L a F u) : Funded q L a F v := by
  obtain ⟨A,t,s⟩ := s

  obtain ⟨B,e'⟩ := same_ae (fun i => (g i).c.Cut) A (h.wr F).page
  refine ⟨B, ?_, (h.wr F).full e' s⟩
  filter_upwards [e,e',t] with i ei ei' ti
  exact ei.tenant ei' ti

end Copies
end OAI.NumberTheory.Langlands.LatticeModifications.Author
