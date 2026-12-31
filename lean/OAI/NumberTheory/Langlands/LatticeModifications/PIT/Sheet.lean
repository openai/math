module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Sheeted packets

P4-P5 horizontal syntax-low. Core definitions.

A batch over years `I` is a family of raw packets. Token grades.
A sheet is a batch decorated by an `Entry`: limiting width, nominal
width in each year, and a credit label (the latter may include a trajectory).

Batch & sheet *formation* free of constraints; validity afterward.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

abbrev Grade := Token → ℤ

/-- Family of raw packets. -/
abbrev Batch {I : Type} (N : I → Ac.{0}) := (i : I) → Pkt (N i) Grade

/-- Entry decorating a batch: nominal widths (limiting and yearly) and yaw
(an extra, typically credit, label). -/
@[ext]
structure Entry (I D : Type) where
  width : Col → ℚ
  year : I → Col → ℚ
  yaw : D

/-- Sheeted packet. -/
@[ext]
structure Sheet {I : Type} (N : I → Ac.{0}) (D : Type) where
  box : Batch N
  tag : Entry I D

variable {I D D' : Type} {N : I → Ac.{0}}

open Classical in
/-- Token word of a grade, if any. -/
def undeg (g : Grade) : Tokens := if h : ∃ a, deg a = g then h.choose else ∅

/-- Token word of a summand. -/
def word {C : Ac.{0}} (x : Atom C Grade) : Tokens := undeg x.g

namespace Batch

/-- Collective footprint. -/
def use (p : Batch N) (i : I) : Tokens :=
  Finset.univ.biUnion fun j => word ((p i).term j)

@[instance_reducible]
def word (w : I → Tokens) (X : ∀ i, N i) : Batch N :=
  fun i => .atom (deg (w i)) (X i)

@[instance_reducible]
def pure (X : ∀ i, N i) : Batch N :=
  fun i => .atom 0 (X i)

@[instance_reducible]
def plus (p q : Batch N) : Batch N :=
  fun i => (p i).plus (q i)

variable [∀ i, Tensor (N i)]

@[instance_reducible]
def unit (N : I → Ac.{0}) [∀ i, Tensor (N i)] : Batch N :=
  fun _ => .unit _ _

@[instance_reducible]
def mul (p q : Batch N) : Batch N :=
  fun i => (p i).mul (q i)

end Batch

namespace Entry

/-- Pure credit with zero nominal widths. -/
def pure (d : D) : Entry I D := ⟨0, 0, d⟩

variable [AddCommGroup D]

instance : Zero (Entry I D) := ⟨pure 0⟩
instance : Add (Entry I D) :=
  ⟨fun a b => ⟨a.width + b.width, a.year + b.year, a.yaw + b.yaw⟩⟩
instance : Neg (Entry I D) := ⟨fun a => ⟨-a.width, -a.year, -a.yaw⟩⟩

instance : Sub (Entry I D) :=
  ⟨fun a b => ⟨a.width - b.width, a.year - b.year, a.yaw - b.yaw⟩⟩

instance : SMul ℕ (Entry I D) :=
  ⟨fun n a => ⟨n • a.width, n • a.year, n • a.yaw⟩⟩

instance : SMul ℤ (Entry I D) :=
  ⟨fun n a => ⟨n • a.width, n • a.year, n • a.yaw⟩⟩

@[simp] theorem width_zero : (0 : Entry I D).width = 0 := rfl
@[simp] theorem width_add (a b : Entry I D) : (a + b).width = a.width + b.width := rfl
@[simp] theorem width_sub (a b : Entry I D) : (a - b).width = a.width - b.width := rfl
@[simp] theorem width_neg (a : Entry I D) : (-a).width = -a.width := rfl
@[simp] theorem width_nsmul (n : ℕ) (a : Entry I D) : (n • a).width = n • a.width := rfl
@[simp] theorem width_zsmul (n : ℤ) (a : Entry I D) : (n • a).width = n • a.width := rfl

@[simp] theorem year_zero : (0 : Entry I D).year = 0 := rfl
@[simp] theorem year_add (a b : Entry I D) : (a + b).year = a.year + b.year := rfl
@[simp] theorem year_sub (a b : Entry I D) : (a - b).year = a.year - b.year := rfl
@[simp] theorem year_neg (a : Entry I D) : (-a).year = -a.year := rfl
@[simp] theorem year_nsmul (n : ℕ) (a : Entry I D) : (n • a).year = n • a.year := rfl
@[simp] theorem year_zsmul (n : ℤ) (a : Entry I D) : (n • a).year = n • a.year := rfl

@[simp] theorem yaw_zero : (0 : Entry I D).yaw = 0 := rfl
@[simp] theorem yaw_add (a b : Entry I D) : (a + b).yaw = a.yaw + b.yaw := rfl
@[simp] theorem yaw_sub (a b : Entry I D) : (a - b).yaw = a.yaw - b.yaw := rfl
@[simp] theorem yaw_neg (a : Entry I D) : (-a).yaw = -a.yaw := rfl
@[simp] theorem yaw_nsmul (n : ℕ) (a : Entry I D) : (n • a).yaw = n • a.yaw := rfl
@[simp] theorem yaw_zsmul (n : ℤ) (a : Entry I D) : (n • a).yaw = n • a.yaw := rfl

instance : AddCommGroup (Entry I D) where
  add_assoc a b c := by apply Entry.ext <;> simp only [width_add, year_add, yaw_add, add_assoc]
  zero_add a := by apply Entry.ext <;> simp
  add_zero a := by apply Entry.ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by apply Entry.ext <;> simp
  nsmul_succ n a := by apply Entry.ext <;> exact AddMonoid.nsmul_succ _ _
  zsmul := (· • ·)
  zsmul_zero' a := by apply Entry.ext <;> simp
  zsmul_succ' n a := by apply Entry.ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n a := by apply Entry.ext <;> exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg a b := by apply Entry.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by apply Entry.ext <;> simp
  add_comm a b := by apply Entry.ext <;> simp [add_comm]

end Entry

namespace Sheet

/-- Change tag. -/
@[instance_reducible]
def «as» (p : Sheet N D) (t : Entry I D') : Sheet N D' := ⟨p.box, t⟩

/-- Biproduct at common tag, taking arbitrarily first tag if they differ. -/
@[instance_reducible]
def plus (p q : Sheet N D) : Sheet N D := ⟨p.box.plus q.box, p.tag⟩

variable [AddCommGroup D]

/-- Add pure yaw. -/
@[instance_reducible]
def tilt (p : Sheet N D) (d : D) : Sheet N D :=
  p.as (p.tag + .pure d)

variable [∀ i, Tensor (N i)]

instance : Mul (Sheet N D) :=
  ⟨fun p q => ⟨p.box.mul q.box, p.tag + q.tag⟩⟩
instance : One (Sheet N D) :=
  ⟨⟨.unit N, 0⟩⟩

theorem mul_box (p q : Sheet N D) : (p * q).box = p.box.mul q.box := rfl
@[simp] theorem mul_tag (p q : Sheet N D) : (p * q).tag = p.tag + q.tag := rfl
@[simp] theorem one_tag : (1 : Sheet N D).tag = 0 := rfl

end Sheet

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
