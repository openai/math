module
public import Mathlib.Algebra.Algebra.Operations

/-!
# Silk spans

Elementary commutative algebra interface for XL model geometry.
`Span F` is just the additive subgroups of a field `F`.
This packaging aims to make automation and rewriting quick.
-/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

def Span (F : Type*) [Field F] := Submodule ℤ F

namespace Span

variable {F : Type*} [Field F]

@[no_expose]
instance : SetLike (Span F) F := inferInstanceAs (SetLike (Submodule ℤ F) F)

@[no_expose]
instance : CommSemiring (Span F) := inferInstanceAs (CommSemiring (Submodule ℤ F))

@[implicit_reducible]
def latt : CompleteLattice (Span F) := inferInstanceAs (CompleteLattice (Submodule ℤ F))

/-- Parameterize lattice by specified operations, using equalities. -/
@[reducible, expose]
def copyCL {α : Type*} (L : CompleteLattice α)
    (le : α → α → Prop) (sup : α → α → α) (bot : α)
    (eqs : le = L.le ∧ sup = L.sup ∧ bot = L.bot) :
    CompleteLattice α where
  le := le
  lt a b := le a b ∧ ¬le b a
  le_refl := by rw [eqs.1]; exact L.le_refl
  le_trans := by rw [eqs.1]; exact L.le_trans
  le_antisymm := by rw [eqs.1]; exact L.le_antisymm
  sup := sup
  le_sup_left := by rw [eqs.1, eqs.2.1]; exact L.le_sup_left
  le_sup_right := by rw [eqs.1, eqs.2.1]; exact L.le_sup_right
  sup_le := by rw [eqs.1, eqs.2.1]; exact L.sup_le
  inf := L.inf
  inf_le_left := by rw [eqs.1]; exact L.inf_le_left
  inf_le_right := by rw [eqs.1]; exact L.inf_le_right
  le_inf := by rw [eqs.1]; exact L.le_inf
  sSup := L.sSup
  sInf := L.sInf
  isLUB_sSup := by rw [eqs.1]; exact L.isLUB_sSup
  isGLB_sInf := by rw [eqs.1]; exact L.isGLB_sInf
  top := L.top
  le_top := by rw [eqs.1]; exact L.le_top
  bot := bot
  bot_le := by rw [eqs.1, eqs.2.2]; exact L.bot_le

lemma lattEqs :
    (fun A B : Span F => ∀ ⦃x : F⦄, x ∈ A → x ∈ B) = latt.le ∧
    (fun A B : Span F => A + B) = latt.sup ∧
    (0 : Span F) = latt.bot := ⟨rfl, rfl, rfl⟩

instance : CompleteLattice (Span F) :=
  copyCL latt _ _ _ lattEqs

instance : AddSubgroupClass (Span F) F :=
  inferInstanceAs (AddSubgroupClass (Submodule ℤ F) F)

instance : IsConcreteLE (Span F) F := ⟨Iff.rfl⟩

instance : MulLeftMono (Span F) := inferInstanceAs (MulLeftMono (Submodule ℤ F))
instance : MulRightMono (Span F) := inferInstanceAs (MulRightMono (Submodule ℤ F))
instance : CanonicallyOrderedAdd (Span F) := inferInstanceAs (CanonicallyOrderedAdd (Submodule ℤ F))
instance : IsOrderedRing (Span F) := inferInstanceAs (IsOrderedRing (Submodule ℤ F))
instance : NoZeroDivisors (Span F) := inferInstanceAs (NoZeroDivisors (Submodule ℤ F))
instance : Nontrivial (Span F) := inferInstanceAs (Nontrivial (Submodule ℤ F))
@[no_expose] instance : Div (Span F) := inferInstanceAs (Div (Submodule ℤ F))

variable {A B C : Span F} {x y : F} {ι : Sort*}

@[ext (iff := false)]
lemma ext (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

/-- Construct from a predicate. -/
def ofPred (P : F → Prop) (zero : P 0) (sub : ∀ ⦃x y⦄, P x → P y → P (x - y)) :
    Span F :=
  let neg {x} (h : P x) : P (-x) := zero_sub x ▸ sub zero h
  let G : AddSubgroup F :=
    { carrier := {x | P x}
      zero_mem' := zero
      neg_mem' := neg
      add_mem' := fun {x y} h g => sub_neg_eq_add x y ▸ sub h (neg g) }
  G.toIntSubmodule

lemma mem_ofPred {P : F → Prop} {zero sub} : x ∈ ofPred P zero sub ↔ P x := Iff.rfl

@[simp]
lemma mem_zero : x ∈ (0 : Span F) ↔ x = 0 := Iff.rfl

lemma one_le : 1 ≤ A ↔ (1 : F) ∈ A := Submodule.one_le

lemma mem_add : x ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := Submodule.mem_sup

@[simp]
lemma mem_top (x : F) : x ∈ (⊤ : Span F) := trivial

@[simp]
lemma mem_inf : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

@[simp]
lemma mem_iInf {s : ι → Span F} : x ∈ ⨅ i, s i ↔ ∀ i, x ∈ s i :=
  Submodule.mem_iInf _

lemma mul_le : A * B ≤ C ↔ ∀ ⦃x y : F⦄, x ∈ A → y ∈ B → x * y ∈ C :=
  Submodule.mul_le.trans ⟨fun h _ _ x y => h _ x _ y, fun h _ x _ y => h x y⟩

lemma mul_mem (xA : x ∈ A) (yB : y ∈ B) : x * y ∈ A * B :=
  mul_le.mp le_rfl xA yB

lemma mem_div : x ∈ A / B ↔ ∀ ⦃y : F⦄, y ∈ B → x * y ∈ A := Iff.rfl

lemma le_div : A ≤ B / C ↔ A * C ≤ B := by
  rw [mul_le]
  exact ⟨fun h _ _ x y => mem_div.mp (h x) y,
    fun h _ x => mem_div.mpr fun _ y => h x y⟩

end Span

variable {F : Type*} [Field F]

def hull (s : Set F) : Span F := Submodule.span ℤ s

variable {A B : Span F} {s : Set F} {x y : F}

lemma hull_le : hull s ≤ A ↔ ∀ ⦃x⦄, x ∈ s → x ∈ A := Submodule.span_le
lemma mem_hull (h : x ∈ s) : x ∈ hull s := hull_le.mp le_rfl h

def atom (x : F) : Span F := hull {x}

@[simp]
lemma atom_le : atom x ≤ A ↔ x ∈ A := by simp [atom, hull_le]

lemma mem_mul_atom : y ∈ A * atom x ↔ ∃ a ∈ A, a * x = y := by
  exact Submodule.mem_mul_span_singleton

scoped notation "⌜" x "⌝" => atom x

lemma mem_atom (x : F) : x ∈ ⌜x⌝ := atom_le.mp le_rfl

lemma mem_atom_mul : y ∈ ⌜x⌝ * A ↔ ∃ a ∈ A, x * a = y := by
  simpa only [mul_comm] using (mem_mul_atom (x := x) (y := y) (A := A))

lemma atom_mul (x y : F) : ⌜x * y⌝ = ⌜x⌝ * ⌜y⌝ := by
  exact map_mul (Submodule.spanSingleton ℤ) x y

@[simp] lemma atom_zero : atom (0 : F) = 0 := Submodule.span_zero_singleton ℤ
@[simp] lemma atom_one : atom (1 : F) = 1 := Submodule.one_eq_span.symm

lemma atom_pow (x : F) (n : ℕ) : ⌜x ^ n⌝ = ⌜x⌝ ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, pow_succ, atom_mul, h]

end OAI.NumberTheory.RankCircuits.XL.Silk
