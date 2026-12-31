module

public import OAI.NumberTheory.Langlands.UFrame.Transfer.Ultra
public import Mathlib.Algebra.Field.Defs

/-!
# Basic operations on germs

Pointwise operations; relations hold if true eventually. We also give transfer rules for
the `ultra` tactic.
-/

@[expose] public section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {X : I → Type*} {Y : I → Type*}
  {α : Type*} {β : Type*}

/-- Tag enabling external scalar/power actions on germ types. Intended only
for specific types (ℕ, ℤ, ℚ≥0, ℚ, ℝ) that cannot conflict with internal actions. -/
class StdScalar (α : Type*) : Prop

instance : StdScalar ℕ := ⟨⟩
instance : StdScalar ℤ := ⟨⟩
instance : StdScalar ℚ≥0 := ⟨⟩
instance : StdScalar ℚ := ⟨⟩

instance [∀ i, NatCast (X i)] : NatCast (U.Germ X) := ⟨fun n => U.cls fun i => (n : X i)⟩

@[ultra_rule]
lemma cls_natCast [∀ i, NatCast (X i)] (n : ℕ) :
    (n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[simp]
lemma std_natCast [NatCast α] (n : ℕ) :
    U.std (n : α) = n := rfl

instance [∀ i, IntCast (X i)] : IntCast (U.Germ X) := ⟨fun n => U.cls fun i => (n : X i)⟩

@[ultra_rule]
lemma cls_intCast [∀ i, IntCast (X i)] (n : ℤ) :
    (n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[simp]
lemma std_intCast [IntCast α] (n : ℤ) :
    U.std (n : α) = n := rfl

instance [∀ i, NNRatCast (X i)] : NNRatCast (U.Germ X) := ⟨fun n => U.cls fun i => (n : X i)⟩

@[ultra_rule]
lemma cls_nnratCast [∀ i, NNRatCast (X i)] (n : ℚ≥0) :
    (n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[simp]
lemma std_nnratCast [NNRatCast α] (n : ℚ≥0) :
    U.std (n : α) = n := rfl

instance [∀ i, RatCast (X i)] : RatCast (U.Germ X) := ⟨fun n => U.cls fun i => (n : X i)⟩

@[ultra_rule]
lemma cls_ratCast [∀ i, RatCast (X i)] (n : ℚ) :
    (n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[simp]
lemma std_ratCast [RatCast α] (n : ℚ) :
    U.std (n : α) = n := rfl

@[ultra_rule]
lemma cls_ofNat [∀ i, NatCast (X i)] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : U.Germ X) = U.cls fun i => (OfNat.ofNat n : X i) := rfl

@[simp]
lemma std_ofNat [NatCast α] (n : ℕ) [n.AtLeastTwo] :
    U.std (OfNat.ofNat n : α) = OfNat.ofNat n := rfl

instance [∀ i, One (X i)] : One (U.Germ X) := ⟨U.cls fun i => (1 : X i)⟩

@[ultra_rule]
lemma cls_one [∀ i, One (X i)] :
    (1 : U.Germ X) = U.cls fun i => (1 : X i) := rfl

@[simp]
lemma std_one [One α] :
    U.std (1 : α) = 1 := rfl

instance [∀ i, Zero (X i)] : Zero (U.Germ X) := ⟨U.cls fun i => (0 : X i)⟩

@[ultra_rule]
lemma cls_zero [∀ i, Zero (X i)] :
    (0 : U.Germ X) = U.cls fun i => (0 : X i) := rfl

@[simp]
lemma std_zero [Zero α] :
    U.std (0 : α) = 0 := rfl

instance [∀ i, Top (X i)] : Top (U.Germ X) := ⟨U.cls fun i => (⊤ : X i)⟩

@[ultra_rule]
lemma cls_top [∀ i, Top (X i)] :
    (⊤ : U.Germ X) = U.cls fun i => (⊤ : X i) := rfl

@[simp]
lemma std_top [Top α] :
    U.std (⊤ : α) = ⊤ := rfl

instance [∀ i, Bot (X i)] : Bot (U.Germ X) := ⟨U.cls fun i => (⊥ : X i)⟩

@[ultra_rule]
lemma cls_bot [∀ i, Bot (X i)] :
    (⊥ : U.Germ X) = U.cls fun i => (⊥ : X i) := rfl

@[simp]
lemma std_bot [Bot α] :
    U.std (⊥ : α) = ⊥ := rfl

instance [∀ i, Neg (X i)] : Neg (U.Germ X) := ⟨U.map (fun _ => Neg.neg)⟩

@[ultra_rule]
lemma cls_neg [∀ i, Neg (X i)] (x : ∀ i, X i) :
    -U.cls x = U.cls fun i => -x i := rfl

@[simp]
lemma std_neg [Neg α] (a : α) :
    U.std (-a) = -U.std a := rfl

instance [∀ i, Inv (X i)] : Inv (U.Germ X) := ⟨U.map (fun _ => Inv.inv)⟩

@[ultra_rule]
lemma cls_inv [∀ i, Inv (X i)] (x : ∀ i, X i) :
    (U.cls x)⁻¹ = U.cls fun i => (x i)⁻¹ := rfl

@[simp]
lemma std_inv [Inv α] (a : α) :
    U.std (a⁻¹) = (U.std a)⁻¹ := rfl

instance [∀ i, Add (X i)] : Add (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· + ·))⟩

@[ultra_rule]
lemma cls_add [∀ i, Add (X i)] (x y : ∀ i, X i) :
    U.cls x + U.cls y = U.cls fun i => x i + y i := rfl

@[simp]
lemma std_add [Add α] (a b : α) :
    U.std (a + b) = U.std a + U.std b := rfl

instance [∀ i, Sub (X i)] : Sub (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· - ·))⟩

@[ultra_rule]
lemma cls_sub [∀ i, Sub (X i)] (x y : ∀ i, X i) :
    U.cls x - U.cls y = U.cls fun i => x i - y i := rfl

@[simp]
lemma std_sub [Sub α] (a b : α) :
    U.std (a - b) = U.std a - U.std b := rfl

instance [∀ i, Mul (X i)] : Mul (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· * ·))⟩

@[ultra_rule]
lemma cls_mul [∀ i, Mul (X i)] (x y : ∀ i, X i) :
    U.cls x * U.cls y = U.cls fun i => x i * y i := rfl

@[simp]
lemma std_mul [Mul α] (a b : α) :
    U.std (a * b) = U.std a * U.std b := rfl

instance [∀ i, Div (X i)] : Div (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· / ·))⟩

@[ultra_rule]
lemma cls_div [∀ i, Div (X i)] (x y : ∀ i, X i) :
    U.cls x / U.cls y = U.cls fun i => x i / y i := rfl

@[simp]
lemma std_div [Div α] (a b : α) :
    U.std (a / b) = U.std a / U.std b := rfl

instance [∀ i, Mod (X i)] : Mod (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· % ·))⟩

@[ultra_rule]
lemma cls_mod [∀ i, Mod (X i)] (x y : ∀ i, X i) :
    U.cls x % U.cls y = U.cls fun i => x i % y i := rfl

@[simp]
lemma std_mod [Mod α] (a b : α) :
    U.std (a % b) = U.std a % U.std b := rfl

instance [∀ i, Max (X i)] : Max (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· ⊔ ·))⟩

@[ultra_rule]
lemma cls_max [∀ i, Max (X i)] (x y : ∀ i, X i) :
    U.cls x ⊔ U.cls y = U.cls fun i => x i ⊔ y i := rfl

@[simp]
lemma std_max [Max α] (a b : α) :
    U.std (a ⊔ b) = U.std a ⊔ U.std b := rfl

instance [∀ i, Min (X i)] : Min (U.Germ X) :=
  ⟨U.map₂ (fun _ => (· ⊓ ·))⟩

@[ultra_rule]
lemma cls_min [∀ i, Min (X i)] (x y : ∀ i, X i) :
    U.cls x ⊓ U.cls y = U.cls fun i => x i ⊓ y i := rfl

@[simp]
lemma std_min [Min α] (a b : α) :
    U.std (a ⊓ b) = U.std a ⊓ U.std b := rfl

instance [∀ i, LE (X i)] : LE (U.Germ X) :=
  ⟨U.Rel (fun _ => (· ≤ ·))⟩

@[ultra_rule]
lemma cls_le [∀ i, LE (X i)] (x y : ∀ i, X i) :
    U.cls x ≤ U.cls y ↔ ∀ᶠ i in U.f, x i ≤ y i := .rfl

@[simp]
lemma std_le [LE α] {a b : α} :
    U.std a ≤ U.std b ↔ a ≤ b := (U.cls_le _ _).trans eventually_const

instance [∀ i, LT (X i)] : LT (U.Germ X) :=
  ⟨U.Rel (fun _ => (· < ·))⟩

@[ultra_rule]
lemma cls_lt [∀ i, LT (X i)] (x y : ∀ i, X i) :
    U.cls x < U.cls y ↔ ∀ᶠ i in U.f, x i < y i := .rfl

@[simp]
lemma std_lt [LT α] {a b : α} :
    U.std a < U.std b ↔ a < b := (U.cls_lt _ _).trans eventually_const

@[ultra_rule]
lemma cls_ge [∀ i, LE (X i)] (x y : ∀ i, X i) :
    U.cls x ≥ U.cls y ↔ ∀ᶠ i in U.f, x i ≥ y i := .rfl

@[ultra_rule]
lemma cls_gt [∀ i, LT (X i)] (x y : ∀ i, X i) :
    U.cls x > U.cls y ↔ ∀ᶠ i in U.f, x i > y i := .rfl

instance [∀ i, SMul (X i) (Y i)] : SMul (U.Germ X) (U.Germ Y) :=
  ⟨U.map₂ (fun _ => (· • ·))⟩

@[ultra_rule]
lemma cls_smul [∀ i, SMul (X i) (Y i)] (x : ∀ i, X i) (y : ∀ i, Y i) :
    U.cls x • U.cls y = U.cls fun i => x i • y i := rfl

lemma std_smul [SMul α β] (a : α) (b : β) :
    U.std (a • b) = U.std a • U.std b := rfl

instance [∀ i, Pow (X i) (Y i)] : Pow (U.Germ X) (U.Germ Y) :=
  ⟨U.map₂ (fun _ => (· ^ ·))⟩

@[ultra_rule]
lemma cls_pow [∀ i, Pow (X i) (Y i)] (x : ∀ i, X i) (y : ∀ i, Y i) :
    U.cls x ^ U.cls y = U.cls fun i => x i ^ y i := rfl

lemma std_pow [Pow α β] (a : α) (b : β) :
    U.std (a ^ b) = U.std a ^ U.std b := rfl

instance [StdScalar α] [∀ i, SMul α (X i)] : SMul α (U.Germ X) :=
  ⟨fun a => U.map fun _ => (a • ·)⟩

@[ultra_rule]
lemma cls_ssmul [StdScalar α] [∀ i, SMul α (X i)] (a : α) (x : ∀ i, X i) :
    a • U.cls x = U.cls fun i => a • x i := rfl

@[simp]
lemma std_ssmul [StdScalar α] [SMul α β] (a : α) (b : β) :
    U.std (a • b) = a • U.std b := rfl

instance [StdScalar α] [∀ i, Pow (X i) α] : Pow (U.Germ X) α :=
  ⟨fun x a => U.map (fun _ => (· ^ a)) x⟩

@[ultra_rule]
lemma cls_spow [StdScalar α] [∀ i, Pow (X i) α] (x : ∀ i, X i) (a : α) :
    U.cls x ^ a = U.cls fun i => x i ^ a := rfl

@[simp]
lemma std_spow [StdScalar β] [Pow α β] (a : α) (b : β) :
    U.std (a ^ b) = U.std a ^ b := rfl

@[simp]
lemma std_smul_eq [StdScalar α] [∀ i, SMul α (X i)] (a : α) (x : U.Germ X) :
    U.std a • x = a • x := by
  induction x using Germ.ind
  rfl

@[simp]
lemma pow_std_eq [StdScalar α] [∀ i, Pow (X i) α] (x : U.Germ X) (a : α) :
    x ^ U.std a = x ^ a := by
  induction x using Germ.ind
  rfl

@[ultra_rule]
lemma cls_natCast' [∀ i, NatCast (X i)] (n : ℕ) :
    (NatCast.natCast n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[ultra_rule]
lemma cls_intCast' [∀ i, IntCast (X i)] (n : ℤ) :
    (IntCast.intCast n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[ultra_rule]
lemma cls_nnratCast' [∀ i, NNRatCast (X i)] (n : ℚ≥0) :
    (NNRatCast.nnratCast n : U.Germ X) = U.cls fun i => (n : X i) := rfl

@[ultra_rule]
lemma cls_ratCast' [∀ i, RatCast (X i)] (n : ℚ) :
    (RatCast.ratCast n : U.Germ X) = U.cls fun i => (n : X i) := rfl

end OAI.NumberTheory.Langlands.UFrame
