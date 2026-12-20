module
-- OAI.NumberTheory.EllipticRank: sparse legality.

public import OAI.NumberTheory.RankCircuits.Ramp.Glacier
public import OAI.NumberTheory.RankCircuits.Ramp.Crystal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

namespace Decimal

variable (b h : ℕ) {n : ℕ}

/-- Top k digits packed. -/
def high (k : ℕ) (x : ZMod n) : ℕ := x.val / b^(h-k)

def expansion (x : ZMod n) (j : Fin h) : ZMod b := (high b h (j.val+1) x : ZMod b)

theorem high_less {k m : ℕ} (le : k ≤ m) (mh : m ≤ h) (x : ZMod n) :
    high b h k x = high b h m x / b ^ (m-k) := by
  rw [high,high,Nat.div_div_eq_div_mul,← pow_add,show h-m+(m-k)=h-k by omega]

theorem split (x : ZMod n) (j : Fin h) :
    high b h (j.val+1) x = (expansion b h x j).val + b * high b h j.val x := by
  rw [expansion, ZMod.val_natCast,
    high_less b h (Nat.le_succ j.val) j.isLt, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, pow_one,
    Nat.mod_add_div]

variable [NeZero n]

theorem prism (width : n = b^h) (x y : ZMod n) {k : ℕ} (kh : k ≤ h) :
    high b h k x = high b h k y ↔
      ∀ j : Fin h, j.val < k → expansion b h x j = expansion b h y j := by
  constructor
  · intro e j hj
    rw [expansion,expansion,high_less b h hj kh, high_less b h hj kh y, e]
  · intro e
    induction k with
    | zero =>
      rw [high,high,Nat.sub_zero,← width,
        Nat.div_eq_of_lt (ZMod.val_lt x), Nat.div_eq_of_lt (ZMod.val_lt y)]
    | succ k ih =>
      let j : Fin h := ⟨k,kh⟩
      rw [split b h x j,split b h y j,e j (Nat.lt_succ_self k)]
      rw [ih (by omega) (fun i p => e i (by omega))]

theorem bijective [NeZero b] (width : n = b^h) :
    Function.Bijective (expansion b h (n:=n)) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, ZMod.card]
  refine ⟨fun x y e => ZMod.val_injective n ?_, width⟩
  simpa [high] using (prism b h width x y (le_refl h)).mpr (fun j _ => congrFun e j)

end Decimal

variable {E : EC.Env} {n : ℕˢ}

abbrev LetterDigit (E : EC.Env) := HZMod (radix E)

@[internal] def places (E : EC.Env) (h : ℕˢ) : ℕˢ := ★[b:=radix E](b ^ h)

@[internal] def expand (x : Packet E ⟶ᵢ HZMod n) (h : ℕˢ) :
    Packet E ⟶ᵢ HFin h ⟶ᵢ LetterDigit E :=
  ★[b:=radix E](fun p => Decimal.expansion b h (x p))

variable {h : ℕˢ} {x : Packet E ⟶ᵢ HZMod n}

theorem expand_same (width : n = places E h) :
    hSame x (expand x h) := by
  standardize with width
  have : NeZero n := by rw [width]; infer_instance
  exact ⟨fun _ _ e => (Decimal.bijective _ _ width).1 e, fun _ _ => congrArg _⟩

theorem expand_uniform [NeZero n] (width : n = places E h) (w : hUniform x) :
    hUniform (expand x h) := by
  standardize with width w
  have : NeZero n := by rw [width]; infer_instance
  exact w.comp (Uniform.equiv (Equiv.ofBijective _ (Decimal.bijective _ _ width)))

theorem expand_crust (width : n = places E h) {k : ℕˢ} (kh : k ≤ h) (p q : Packet E) :
    crust x (places E (h-k)) p = crust x (places E (h-k)) q ↔
      ∀ j : HFin h, hval j < k → expand x h p j = expand x h q j := by
  standardize with width kh
  have : NeZero n := by rw [width]; infer_instance
  exact Decimal.prism _ _ width _ _ kh

/-- Digit thresholds at precision p. -/
@[internal] def notch (E : EC.Env) (h : ℕˢ) (p : ℝˢ) : HFin h ⟶ᵢ ℝˢ :=
  opack fun j => p - bitDepth E (hval j)

theorem notch_val (j : HFin h) (p : ℝˢ) :
    notch E h p j = p - bitDepth E (hval j) :=
  by standardize; rfl

theorem notch_crust (width : n = places E h) (p : ℝˢ) (u : ℕˢ)
    (cap : p - stamp u ≤ h * bitMass E) :
    hSame (crust x (places E (h-length E (p-stamp u))))
      (face (expand x h) (screen (notch E h p) u)) := by
  have e (j : HFin h) : hval j < length E (p-stamp u) ↔ stamp u ≤ notch E h p j := by
    rw [lt_length,notch_val]; constructor <;> intro <;> cash
  apply same_screen
  intro a b
  simp only [expand_crust width (length_le E cap),e]

end OAI.NumberTheory.RankCircuits.Ramp
