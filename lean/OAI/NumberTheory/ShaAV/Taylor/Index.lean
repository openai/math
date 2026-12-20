module

public import Mathlib.Data.Finsupp.Weight

/-!
# Taylor packet indices

The Taylor packet index type records monomials within a weighted cutoff.
It is a direct analogue of a subtype; the dedicated structure allows an
unambiguous `Fintype` instance.
-/

public section
noncomputable section
namespace SAV.Taylor

variable {σ : Type*} (w : σ → ℕ) (n : ℕ)

/-- Monomial indices of weight ≤ n. -/
@[ext]
structure idx where
  val : σ →₀ ℕ
  property : val.weight w ≤ n

namespace idx

/-- Identify with the corresponding subtype. -/
@[expose]
def equivSubtype : idx w n ≃ {d : σ →₀ ℕ // d.weight w ≤ n} where
  toFun a := ⟨a.val, a.property⟩
  invFun d := ⟨d.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {w n}

instance : CoeOut (idx w n) (σ →₀ ℕ) := ⟨val⟩

theorem val_injective : Function.Injective (val : idx w n → _) :=
  fun _ _ h ↦ idx.ext h

@[simp]
theorem val_inj {a b : idx w n} : a.val = b.val ↔ a = b :=
  val_injective.eq_iff

@[simp]
theorem weight_le (a : idx w n) : a.val.weight w ≤ n :=
  a.property

instance [DecidableEq σ] : DecidableEq (idx w n) :=
  fun _ _ ↦ decidable_of_iff _ val_inj

instance : Zero (idx w n) := ⟨⟨0, by simp⟩⟩

@[simp]
theorem val_zero : (0 : idx w n).val = 0 := rfl

@[simp]
theorem val_eq_zero (a : idx w n) : a.val = 0 ↔ a = 0 := val_inj (a := a) (b := 0)

instance : Inhabited (idx w n) := ⟨0⟩

theorem finite [Finite σ] (hw : ∀ i, 0 < w i) : Finite (idx w n) := by
  haveI : Finite {d : σ →₀ ℕ // d.weight w ≤ n} :=
    Finsupp.finite_of_nat_weight_le w (fun i ↦ (hw i).ne') n
  exact Finite.of_equiv _ (equivSubtype w n).symm

instance [Finite σ] [h : Fact (∀ i, 0 < w i)] : Fintype (idx w n) :=
  @Fintype.ofFinite _ (finite h.out)

end idx

section

variable {w}

theorem degree_le_weight (hw : ∀ i, 0 < w i) (d : σ →₀ ℕ) :
    d.degree ≤ d.weight w := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw i)

end

/-- Standard weights: 1 in the curve direction `z`, `e` in other directions. -/
def weights (z : σ) (e : ℕ) : σ → ℕ :=
  by classical exact fun i ↦ if i = z then 1 else e

section

variable (z : σ) (e : ℕ)

@[simp]
theorem weights_self : weights z e z = 1 := by
  simp [weights]

variable {z} in
theorem weights_of_ne {i : σ} (hi : i ≠ z) : weights z e i = e := by
  simp [weights, hi]

theorem weights_apply [DecidableEq σ] (i : σ) :
    weights z e i = if i = z then 1 else e := by
  split
  · subst i; exact weights_self z e
  · exact weights_of_ne _ ‹_›

theorem weights_pos {e : ℕ} (he : 0 < e) (i : σ) : 0 < weights z e i := by
  classical
  rw [weights_apply]
  split
  · exact Nat.zero_lt_one
  · exact he

instance [NeZero e] : Fact (∀ i, 0 < weights z e i) :=
  ⟨weights_pos z (NeZero.pos e)⟩

end

instance : Fact (∀ i, 0 < (1 : σ → ℕ) i) :=
  ⟨fun _ ↦ Nat.zero_lt_one⟩

end SAV.Taylor
