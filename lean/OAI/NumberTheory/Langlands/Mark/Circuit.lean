module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Gates on marker wires

For Paper 9 SW-R1. Certain tags among `Packet.Wire` are marker tags,
each with a finite alphabet. We have two groups in play: `Packet.Sym`
(all tag-preserving wire permutations), and `Circuit` (bijections on
finite products of marker alphabets). This file gives the alphabet and
circuit group definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

/-- Tag of a marker wire with alphabet size `n+2`. -/
def tag (n : ℕ) : Tag := .inr n

theorem tag_injective : Function.Injective tag := by
  intro i j h
  exact_mod_cast Sum.inr.inj h

def IsMarker (t : Tag) : Prop := ∃ n, tag n = t

open Classical in
def size (t : Tag) : ℕ :=
  if h : ∃ n, tag n = t then h.choose + 2 else 1

@[simp] theorem size_tag (n) : size (tag n) = n + 2 := by
  have h : ∃ m, tag m = tag n := ⟨n, rfl⟩
  rw [size, dite_eq_left h, tag_injective h.choose_spec]

instance size_neZero (t) : NeZero (size t) := by
  unfold size
  split <;> infer_instance

/-- Marker alphabet. On all other tags the alphabet is trivial. -/
abbrev Alpha (t : Tag) := Fin (size t)

theorem subsingleton_alpha {t} (ht : ¬IsMarker t) : Subsingleton (Alpha t) := by
  unfold IsMarker at ht
  unfold Alpha size
  rw [dite_eq_right ht]
  infer_instance

/-- Configuration on all wires. -/
structure Config where
  val (w : Wire) : Alpha w.tag

instance : CoeFun Config (fun _ => (w : Wire) → Alpha w.tag) := ⟨Config.val⟩
attribute [coe] Config.val

@[ext]
theorem Config.ext {x y : Config} (h : ∀ w, x w = y w) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Inhabited Config := ⟨⟨fun _ => 0⟩⟩

instance : MulAction Sym Config where
  smul g x := ⟨fun w => x (g⁻¹ • w)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_config_apply (g : Sym) (x : Config) (w : Wire) :
    (g • x) w = x (g⁻¹ • w) := rfl

/-- Configurations equal on a set of wires. -/
def Agree (s : Set Wire) (x y : Config) : Prop := ∀ w ∈ s, x w = y w

/-- One half of a circuit's support condition. -/
structure Moves (s : Set Wire) (f : Config → Config) : Prop where
  off : ∀ x, Agree sᶜ (f x) x
  within : ∀ ⦃x y⦄, Agree s x y → Agree s (f x) (f y)

variable {s t : Set Wire} {x y z : Config}

theorem Agree.refl (s) (x) : Agree s x x := fun _ _ => rfl
theorem Agree.symm (h : Agree s x y) : Agree s y x := fun w hw => (h w hw).symm
theorem Agree.trans (h : Agree s x y) (k : Agree s y z) : Agree s x z :=
  fun w hw => (h w hw).trans (k w hw)
theorem Agree.mono (h : Agree t x y) (st : s ⊆ t) : Agree s x y :=
  fun w hw => h w (st hw)

theorem Agree.eq (h : Agree s x y) (k : Agree sᶜ x y) : x = y := by
  ext w : 1
  by_cases hw : w ∈ s
  · exact h w hw
  · exact k w hw

theorem exists_agree (s) (x y) : ∃ z, Agree s z x ∧ Agree sᶜ z y := by
  classical
  exact ⟨⟨fun w => if w ∈ s then x w else y w⟩, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

variable {f g : Config → Config}

theorem Moves.id (s) : Moves s id := ⟨fun x => .refl _ x, fun _ _ h => h⟩

theorem Moves.comp (hf : Moves s f) (hg : Moves s g) : Moves s (f ∘ g) :=
  ⟨fun x => (hf.off _).trans (hg.off x), fun _ _ h => hf.within (hg.within h)⟩

theorem Moves.mono (hf : Moves s f) (st : s ⊆ t) : Moves t f := by
  refine ⟨fun x _ h => hf.off x _ (fun a => h (st a)), ?_⟩
  intro x y h w hw
  by_cases hs : w ∈ s
  · exact hf.within (h.mono st) w hs
  · rw [hf.off x w hs, hf.off y w hs, h w hw]

theorem Moves.within_of_injective (hf : Moves s f) (hi : Function.Injective f)
    (h : Agree s (f x) (f y)) : Agree s x y := by
  obtain ⟨z, hx, hy⟩ := exists_agree s x y
  have : z = y := hi <| ((hf.within hx).trans h).eq
    ((hf.off z).trans (hy.trans (hf.off y).symm))
  exact this ▸ hx.symm

theorem Moves.inv {p : Equiv.Perm Config} (hp : Moves s p) : Moves s p.symm := by
  refine ⟨fun x => ?_, fun x y h => hp.within_of_injective p.injective ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (hp.off (p.symm x)).symm
  · simpa only [Equiv.apply_symm_apply]

def circuitSubgroup : Subgroup (Equiv.Perm Config) where
  carrier := {p | ∃ s : Set Wire, s.Finite ∧ Moves s p}
  one_mem' := ⟨∅, Set.finite_empty, Moves.id _⟩
  mul_mem' := by
    rintro p q ⟨s, fs, hp⟩ ⟨t, ft, hq⟩
    exact ⟨s ∪ t, fs.union ft,
      (hp.mono Set.subset_union_left).comp (hq.mono Set.subset_union_right)⟩
  inv_mem' := by
    rintro p ⟨s, fs, hp⟩
    exact ⟨s, fs, hp.inv⟩

/-- Circuits: permutations acting on finitely many coordinates only. -/
def Circuit := ↥circuitSubgroup

instance : Group Circuit := inferInstanceAs (Group (↥circuitSubgroup))

def Circuit.perm (c : Circuit) : Equiv.Perm Config := c.1

def Circuit.app (c : Circuit) : Config → Config := c.perm

instance : CoeFun Circuit (fun _ => Config → Config) := ⟨Circuit.app⟩
attribute [coe] Circuit.app

@[ext]
theorem Circuit.ext {c d : Circuit} (h : ∀ x, c x = d x) : c = d :=
  Subtype.ext (Equiv.ext h)

def Circuit.mk (p : Equiv.Perm Config) (fs : s.Finite) (hp : Moves s p) : Circuit :=
  ⟨p, s, fs, hp⟩

theorem Circuit.exists_moves (c : Circuit) : ∃ s : Set Wire, s.Finite ∧ Moves s c := c.2

@[simp] theorem Circuit.one_apply (x) : (1 : Circuit) x = x := rfl
@[simp] theorem Circuit.mul_apply (c d : Circuit) (x) : (c * d) x = c (d x) := rfl
@[simp] theorem Circuit.inv_apply (c : Circuit) (x) : c⁻¹ (c x) = x :=
  c.perm.symm_apply_apply x
@[simp] theorem Circuit.apply_inv (c : Circuit) (x) : c (c⁻¹ x) = x :=
  c.perm.apply_symm_apply x

end OAI.NumberTheory.Langlands.Mark
