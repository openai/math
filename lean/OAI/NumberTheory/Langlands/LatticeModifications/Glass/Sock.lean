module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Retune.Jingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco

/-!
# Pose on one slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

variable {v : Venue l y} {A : Badges} {k : ℕ}

/-- Reaching a single slot. -/
abbrev Plays (A : Badges) (k : ℕ) :=
  A.slots = {k}

namespace Plays

variable (e : Plays A k)
include e

lemma index : k ∈ A.slots := e.ge (by simp)

lemma slot (j : A.slots) : j = ⟨k, e.index⟩ :=
  Subtype.ext (Finset.mem_singleton.mp (e.le j.2))

lemma atSlot : A.atSlot k = A := by
  ext a
  rw [Badges.mem_atSlot]
  exact and_iff_left_of_imp (fun h =>
    Finset.mem_singleton.mp (e.le (Finset.mem_image_of_mem _ h)))

def sock (x : (v.quake k).Pair) (L : AutoSpace S.n F) (d : Badge → Offset S.n F) :
    v.Pose A.slots where
  pair j := (congrArg Subtype.val (e.slot j)).symm ▸ ({x with label := L} : (v.quake k).Pair)
  offset := d

lemma pair (x : (v.quake k).Pair) (L d) :
    (e.sock x L d).pair ⟨k,e.index⟩ = {x with label := L} := rfl

lemma label (x : (v.quake k).Pair) (L d) (j) :
    (e.sock x L d).label j = L := by rw [e.slot j]; rfl

lemma retune (w : v.Pose A.slots) (L) (d : Badge → Offset S.n F)
    (h : ∀ a ∈ A, (Offset.adel (w.offset a))⁻¹ • w.label ⟨k,e.index⟩ =
      (Offset.adel (d a))⁻¹ • L) :
    Retune A w (e.sock (w.pair ⟨k,e.index⟩) L d) where
  string j := by rw [e.slot j]; rfl
  label a ha hk := by rw [e.slot ⟨_,hk⟩]; exact h _ ha

end Plays

variable (r : Station I l y) (A : Badges)

def Rim (i) (d : Badge → Offset S.n F) :=
  ∀ a ∈ A, d a ∈ (S.chartAt (r.x a).style).cube ((r.x a).rim (r.micro i a))

variable {r A} {N : Plinth r.v k} {B : Badges} {d f : Badge}

lemma rewire (e : Plays A k) (fast : r.Fast U A k d)
    (s : r.Stucco U B k f N) (sub : A ⊆ B)
    (flight : Flight U A r.x r.micro) :
    ∀ᶠ i in U.f, ∀ x ∈ N.addresses i, ∀ c : Badge → Offset S.n F,
      (∀ a ∈ A, c a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)) →
      ∀ w, ∃ j, s.branch i d j = w ∧ ∃ c', Rim r A i c' ∧
        ∀ a ∈ A, (Offset.adel (c a))⁻¹ • x = (Offset.adel (c' a))⁻¹ • s.label i j := by
  classical
  filter_upwards [s.recenter A sub flight d fast] with i hi x hx c hc w
  rw [e.atSlot] at hi
  obtain ⟨j, hj, e⟩ := hi x hx c hc w
  choose! c' h using e
  exact ⟨j, hj, c', fun a ha => (h a ha).1, fun a ha => (h a ha).2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
