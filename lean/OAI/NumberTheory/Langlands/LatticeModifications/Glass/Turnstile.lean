module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater

/-!
# Seats across a turnstile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater.Wave

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

variable {N : Stand r.v Z} {v : Viewport U} {L R : Finset ℕ}
    {h : Theater N v} (w : h.Wave) {i : I} {s : h.Seat i}

lemma localize (l : L ⊆ Z) (hs : s ∈ w.seats i) :
    h.localize l i s ∈ (w.restrict l).seats i :=
  Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hs (liftSlot l k)

set_option backward.isDefEq.respectTransparency.types false in
lemma zip (l : L ⊆ Z) (r : R ⊆ Z) (e : L ∪ R = Z) (d : Disjoint L R)
    {x : (h.restrict l).Seat i} {y : (h.restrict r).Seat i}
    (hx : x ∈ (w.restrict l).seats i) (hy : y ∈ (w.restrict r).seats i) :
    ∃ s ∈ w.seats i, h.localize l i s = x ∧ h.localize r i s = y := by
  have g (k : Z) (hk : k.val ∉ L) : k.val ∈ R :=
    (Finset.mem_union.mp (e.ge k.2)).resolve_left hk
  refine ⟨fun k => if hk : k.val ∈ L then x ⟨k, hk⟩ else y ⟨k, g k hk⟩, ?_, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro k
    split
    · exact Fintype.mem_piFinset.mp hx ⟨k, _⟩
    · exact Fintype.mem_piFinset.mp hy ⟨k, _⟩
  · funext k
    simp [Theater.localize, liftSlot]
  · funext k
    simp [Theater.localize, liftSlot, Finset.disjoint_left.mp d.symm k.2]

lemma tint_starts (l : L ⊆ Z) (c : Cast Z) (s : h.Seat i) {a : Badge} (ha : a.slot ∈ L) :
    c.tint (w.starts i s) a = (c.restrict l).tint
      ((w.restrict l).starts i (h.localize l i s)) a := by
  rw [c.play _ ⟨a.slot, l ha⟩ rfl, (c.restrict l).play _ ⟨a.slot, ha⟩ rfl]
  rfl

lemma tint_notes (l : L ⊆ Z) (c : Cast Z) (s : h.Seat i) {a : Badge} (ha : a.slot ∈ L) :
    c.tint (w.notes i s) a = (c.restrict l).tint
      ((w.restrict l).notes i (h.localize l i s)) a := by
  rw [c.play _ ⟨a.slot, l ha⟩ rfl, (c.restrict l).play _ ⟨a.slot, ha⟩ rfl]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater.Wave
namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open scoped Classical

variable {Z L : Finset ℕ} {F : Badge → Type*}

/-- Gather slot fields on respective badges, with fallback. -/
def gather (z : ∀ a, F a) (x : Z → ∀ a, F a) (a) : F a :=
  if h : a.slot ∈ Z then x ⟨a.slot, h⟩ a else z a

lemma gather_eq (z : ∀ a, F a) (x : Z → ∀ a, F a) (k : Z) {a : Badge} (ha : a.slot = k) :
    gather z x a = x k a := by
  have h : a.slot ∈ Z := ha ▸ k.2
  have e : (⟨a.slot, h⟩ : Z) = k := Subtype.ext ha
  rw [gather, dite_eq_left h, e]

lemma gather_restrict (z : ∀ a, F a) (x : Z → ∀ a, F a) (l : L ⊆ Z)
    {a : Badge} (ha : a.slot ∈ L) :
    gather z x a = gather z (fun k => x (liftSlot l k)) a := by
  rw [gather_eq _ _ ⟨_, l ha⟩ rfl, gather_eq _ _ ⟨_, ha⟩ rfl]

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
