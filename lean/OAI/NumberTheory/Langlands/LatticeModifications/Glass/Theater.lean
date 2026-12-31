module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.SceneCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Voicing

/-!
# A theater on one joint stand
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

open Role Crystal
open scoped Classical

/-- Slot lead injects the slot melody into badges. -/
structure Cast (Z : Finset ℕ) where
  lead : Z → Badge
  slot (k) : (lead k).slot = k

def Cast.embed (c : Cast Z) : Z ↪ Badge :=
  ⟨c.lead, fun _ _ e => Subtype.ext ((c.slot _).symm.trans (e ▸ c.slot _))⟩

abbrev Cast.tint (c : Cast Z) := voice c.embed 0

lemma Cast.active (c : Cast Z) (q) (k) : c.tint q (c.lead k) = q k :=
  voice_apply ..

lemma Cast.silent (c : Cast Z) (q) (k : Z) {a : Badge} (ha : a.slot = k)
    (h : a ≠ c.lead k) : c.tint q a = 0 := by
  refine voice_else _ _ _ ?_
  rintro ⟨j, rfl⟩
  obtain rfl : k = j := Subtype.ext (ha.symm.trans (c.slot _))
  exact h rfl

variable {L : Finset ℕ}
abbrev liftSlot (l : L ⊆ Z) (k : L) : Z := ⟨k, l k.2⟩

def Cast.restrict (c : Cast Z) (l : L ⊆ Z) : Cast L :=
  ⟨fun k => c.lead (liftSlot l k), fun _ => c.slot _⟩

lemma Cast.play (c : Cast Z) (q) (k : Z) {a : Badge} (ha : a.slot = k) :
    c.tint q a = Glass.cheap (c.lead k) (q k) a := by
  by_cases e : a = c.lead k
  · rw [e, c.active, Glass.cheap, Pi.single_eq_same]

  · rw [c.silent _ _ ha e, Glass.cheap, Pi.single_eq_of_ne e]

/-- One issuance at a depth center. -/
structure Theater (N : Stand r.v Z) (v : Viewport U) where
  z : Depth S Z
  step : Z → ℝ
  clear (k : Z) : CanRise (N.atSlot k).cone (Function.curry z k) (step k)
  hall (k : Z) : Hall (N.atSlot k) v (Function.curry z k)

namespace Theater

variable {N : Stand r.v Z} {v : Viewport U}
  (h : Theater N v)

lemma center : h.z ∈ N.cone := fun k => (h.clear k).center

lemma jog (s) : Glass.jog h.step h.z s ∈ N.cone := by
  intro k
  rw [Glass.jog, Function.curry_uncurry]
  split
  · exact move_mem (h.clear k) _
  · exact (h.clear k).center

def restrict (l : L ⊆ Z) : Theater (N.restrict l) v where
  z := proj l h.z
  step k := h.step (liftSlot l k)
  clear k := h.clear (liftSlot l k)
  hall k := h.hall (liftSlot l k)

abbrev Seat (i) := ∀ k, (h.hall k).Seat i

abbrev localize (l : L ⊆ Z) (i) (s : h.Seat i) : (h.restrict l).Seat i :=
  fun k => s (liftSlot l k)

abbrev Wave := ∀ k, Scene (h.hall k)

namespace Wave
variable {h} (w : h.Wave)

def restrict (l : L ⊆ Z) : (h.restrict l).Wave :=
  fun k => w (liftSlot l k)

def seats (i) : Finset (h.Seat i) :=
  Fintype.piFinset fun k => ((w k).crowd i).seats

def starts (i) (s : h.Seat i) (k) := (w k).t i (s k).1
def notes (i) (s : h.Seat i) (k) := (w k).g i (s k).1

def Lit (D : Program) (c : Cast Z) (t : Tint) :=
  ∀ k, ∃ q, (w k).Lit D (c.lead k) q ∧
    ∀ a : Badge, a.slot = k → t a = Glass.cheap (c.lead k) q a

lemma Lit.restrict {w : h.Wave} {D c t} (lit : w.Lit D c t)
    (l : L ⊆ Z) : (w.restrict l).Lit D (c.restrict l) t :=
  fun k => lit (liftSlot l k)

def Playing (c : Cast Z) ratio :=
  ∀ k, (w k).Playing (c.lead k) ratio

lemma Playing.restrict {w : h.Wave} {c ratio} (play : w.Playing c ratio)
    (l : L ⊆ Z) : (w.restrict l).Playing (c.restrict l) ratio :=
  fun k => play (liftSlot l k)

end Wave
end Theater

structure Floor (D : Program) (s t : Tint) : Prop where
  le : s ≤ t
  low : ∀ a : Badge, ∀ r ∈ D.launches, s ≤ Glass.cheap a r

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
