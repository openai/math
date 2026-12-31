module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-! # Distance bounds using a shrinking operator -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Shrinking by powers of a uniformizer on a partially ordered type. -/
class ShrinkAction (X : Type) [PartialOrder X] where
  shrinkBy : ℤ → X → X
  shrinkBy_zero (x : X) : shrinkBy 0 x = x
  shrinkBy_add (i j : ℤ) (x : X) : shrinkBy (i + j) x = shrinkBy i (shrinkBy j x)
  shrinkBy_mono (i : ℤ) : Monotone (shrinkBy i)
  shrinkBy_one_le (x : X) : shrinkBy 1 x ≤ x

export ShrinkAction (shrinkBy shrinkBy_zero shrinkBy_add shrinkBy_mono shrinkBy_one_le)
attribute [simp] shrinkBy_zero

variable {X Y : Type} [PartialOrder X] [PartialOrder Y] [ShrinkAction X] [ShrinkAction Y]

lemma shrinkBy_le_iff (i : ℤ) (x y : X) :
    shrinkBy i x ≤ y ↔ x ≤ shrinkBy (-i) y := by
  constructor
  · intro h; simpa [← shrinkBy_add] using shrinkBy_mono (-i) h
  · intro h; simpa [← shrinkBy_add] using shrinkBy_mono i h

lemma shrinkBy_anti (x : X) : Antitone (shrinkBy · x) := by
  intro i j h
  change shrinkBy j x ≤ shrinkBy i x
  obtain ⟨n, e⟩ : ∃ n : ℕ, j = (n : ℤ) + i := ⟨(j-i).toNat, by omega⟩
  subst j
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n.succ : ℤ) + i = 1 + (n + i) by omega, shrinkBy_add]
    exact le_trans (shrinkBy_one_le _) ih

/-- Distance bound on a type with shrinking. -/
structure Within (a : ℕ) (x y : X) : Prop where
  forward : shrinkBy a x ≤ y
  backward : shrinkBy a y ≤ x

/-- Bounded distance. -/
def Commens (x y : X) : Prop := ∃ a, Within a x y

namespace Within

variable {a b : ℕ} {x y z : X}

lemma mono (h : Within a x y) (le : a ≤ b) : Within b x y :=
  ⟨le_trans (shrinkBy_anti x (by omega : (a : ℤ) ≤ b)) h.forward,
    le_trans (shrinkBy_anti y (by omega : (a : ℤ) ≤ b)) h.backward⟩

@[simp] lemma zero : Within 0 x y ↔ x = y := by
  constructor
  · rintro ⟨f, b⟩
    simp only [Nat.cast_zero, shrinkBy_zero] at f b
    exact le_antisymm f b
  · rintro rfl; constructor <;> simp

@[refl, simp] lemma refl (a : ℕ) (x : X) : Within a x x :=
  (zero.mpr rfl).mono (Nat.zero_le a)

@[symm] lemma symm (h : Within a x y) : Within a y x :=
  ⟨h.backward, h.forward⟩

lemma trans (h : Within a x y) (k : Within b y z) : Within (a+b) x z := by
  constructor
  · rw [Nat.cast_add, add_comm, shrinkBy_add]
    exact (shrinkBy_mono _ h.forward).trans k.forward
  · rw [Nat.cast_add, shrinkBy_add]
    exact (shrinkBy_mono _ k.backward).trans h.backward

lemma commens (h : Within a x y) : Commens x y := ⟨a, h⟩

lemma shrink_self (i : ℤ) (x : X) : Within i.natAbs (shrinkBy i x) x := by
  constructor
  · rw [← shrinkBy_add]
    simpa using shrinkBy_anti x (by omega : (0 : ℤ) ≤ i.natAbs + i)
  · exact shrinkBy_anti x (by omega)

end Within

namespace Commens

variable {x y z : X}

@[refl, simp] lemma refl (x : X) : Commens x x := (Within.refl 0 x).commens

@[symm] lemma symm : Commens x y → Commens y x
  | ⟨_, h⟩ => h.symm.commens

lemma trans : Commens x y → Commens y z → Commens x z
  | ⟨_, h⟩, ⟨_, k⟩ => (h.trans k).commens

lemma shrink_self (i : ℤ) (x : X) : Commens (shrinkBy i x) x :=
  (Within.shrink_self i x).commens

end Commens

structure ShrinkHom (f : X → Y) : Prop where
  mono : Monotone f
  shrink (i : ℤ) (x : X) : f (shrinkBy i x) = shrinkBy i (f x)

lemma Within.map {a : ℕ} {x y : X} (h : Within a x y) {f : X → Y}
    (hf : ShrinkHom f) : Within a (f x) (f y) := by
  constructor <;> rw [← hf.shrink]
  · exact hf.mono h.forward
  · exact hf.mono h.backward

lemma Commens.map {x y : X} (h : Commens x y) {f : X → Y}
    (hf : ShrinkHom f) : Commens (f x) (f y) := by
  obtain ⟨a, h⟩ := h; exact (h.map hf).commens

lemma ShrinkHom.shrinkBy (i : ℤ) : ShrinkHom (shrinkBy i : X → X) :=
  ⟨shrinkBy_mono _, fun _ _ => by rw [← shrinkBy_add, ← shrinkBy_add, add_comm]⟩

variable {E : Type}

instance : ShrinkAction (E → X) where
  shrinkBy i x e := shrinkBy i (x e)
  shrinkBy_zero _ := funext fun _ => shrinkBy_zero _
  shrinkBy_add _ _ _ := funext fun _ => shrinkBy_add ..
  shrinkBy_mono i _ _ h e := shrinkBy_mono i (h e)
  shrinkBy_one_le _ _ := shrinkBy_one_le _

@[simp] lemma shrinkBy_apply (i : ℤ) (x : E → X) (e : E) :
    shrinkBy i x e = shrinkBy i (x e) := rfl

lemma ShrinkHom.pi {f : E → X → Y} (h : ∀ e, ShrinkHom (f e)) :
    ShrinkHom (fun x : E → X => fun e => f e (x e)) :=
  ⟨fun _ _ l e => (h e).mono (l e), fun i x => funext fun e => (h e).shrink i (x e)⟩

variable {a : ℕ} {x y : E → X}

lemma Within.apply (h : Within a x y) (e : E) : Within a (x e) (y e) :=
  ⟨h.forward e, h.backward e⟩

lemma Within.pi (h : ∀ e, Within a (x e) (y e)) : Within a x y :=
  ⟨fun e => (h e).forward, fun e => (h e).backward⟩

lemma Commens.apply (h : Commens x y) (e : E) : Commens (x e) (y e) := by
  obtain ⟨a, h⟩ := h; exact (h.apply e).commens

lemma Commens.pi [Finite E] (h : ∀ e, Commens (x e) (y e)) : Commens x y := by
  let := Fintype.ofFinite E
  choose a ha using h
  exact ⟨Finset.univ.sup a, .pi fun e => (ha e).mono (Finset.le_sup (Finset.mem_univ e))⟩

end OAI.NumberTheory.Langlands.LatticeModifications
