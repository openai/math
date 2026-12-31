module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Notch

/-!
# Casting a role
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

namespace Role

def Casts (X : Role U r) (c : Cast Z) :=
  ∀ k : Z, r.Fast U X.A k (c.lead k)

structure Dress (X : Role U r) (N : Stand r.v Z) (c : Cast Z) : Prop extends X.Stall N where
  casts : X.Casts c

variable {X : Role U r} {c : Cast Z} {N : Stand r.v Z}

lemma casts (s : X.A.slots = Z) : ∃ c : Cast Z, X.Casts c := by
  choose g h using fun k : Z => X.valid.flight.fastest (s.ge k.property)
  exact ⟨⟨g, fun k => (Badges.mem_atSlot.mp (h k).1).2⟩, h⟩

lemma Casts.mem (d : X.Casts c) (k) : c.lead k ∈ X.A :=
  (Badges.mem_atSlot.mp (d k).1).1

lemma Casts.uniq (d : X.Casts c) {k : Z} {a} (f : r.Fast U X.A k a) : c.lead k = a :=
  (d k).unique f

lemma Casts.mono (d : X.Casts c) {Y : Role U r} (sub : Y.A ⊆ X.A) {L}
    (l : L ⊆ Z) (holds : ∀ k : L, c.lead (liftSlot l k) ∈ Y.A) :
    Y.Casts (c.restrict l) := by
  intro k
  refine ⟨Badges.mem_atSlot.mpr ⟨holds k, c.slot _⟩, fun b hb => ?_⟩
  obtain ⟨g, e⟩ := Badges.mem_atSlot.mp hb
  exact (d (liftSlot l k)).2 b (Badges.mem_atSlot.mpr ⟨sub g, e⟩)

lemma Dress.pace (d : X.Dress N c) (k : Z) :
    Tempo r U (N.atSlot k) X.A (c.lead k) := by
  obtain ⟨a, pa⟩ := Tempo.obtain_tempo (d.staff.2 k) X.valid
  exact d.casts.uniq pa.fast ▸ pa

lemma Stall.live (s : X.Stall N) (g : Z.Nonempty) : X.A.Nonempty :=
  Finset.image_nonempty.mp (show X.A.slots.Nonempty from s.slots ▸ g)

variable (m : Yoke X Z)

lemma Dress.left (d : X.Dress N c) :
    m.c.left.Dress (m.left N) (c.restrict m.lmem) := by
  refine ⟨m.stall_left d.toStall, d.casts.mono m.c.cat.left _ ?_⟩
  intro k
  let i := liftSlot m.lmem k
  have g := (d.casts i).1
  rw [m.c.cat.slotLeft m.apart] at g
  · exact (Badges.mem_atSlot.mp g).1
  · exact m.west.ge k.2

lemma Dress.right (d : X.Dress N c) :
    m.c.right.Dress (m.right N) (c.restrict m.rmem) := by
  refine ⟨m.stall_right d.toStall, d.casts.mono m.c.cat.right _ ?_⟩
  intro k
  let i := liftSlot m.rmem k
  have g := (d.casts i).1
  rw [m.c.cat.symm.slotLeft m.apart.symm] at g
  · exact (Badges.mem_atSlot.mp g).1
  · exact m.east.ge k.2

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
