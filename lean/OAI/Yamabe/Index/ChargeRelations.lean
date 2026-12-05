module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OAI

public section

namespace Yamabe.Index.ChargeFormula

/-! The arithmetic step: consequences of the representation identities and
of index additivity for each block as a function of the three charges.
Kept abstract so integer arithmetic does not have to look at huge analytic
terms during automation.
-/

abbrev Charges := Fin 3 → ℤ

/-- The relations live over ℤ; `s` is adjoint scalar ASD, `A` adjoint full ASD,
`M` matter, `T` trilinear subrepresentation within matter. -/
structure Relations (s : ℤ) (A M T : Charges → ℤ) : Prop where
  scalar : s = 1
  untwisted : M 0 = 0
  rotate (k l : Charges) : T k + T l = T (k + l) + T 0
  triple (k : Charges) (p : Equiv.Perm (Fin 3)) : T k = T (k ∘ p)
  anchor : T ![-1, 0, 0] = (s + s) + (s + s)
  matter (k : Charges) :
    M k + M k + T ![k 0, 0, 0] =
      (let w := T ![k 0, k 1, k 1]
       (w + w + (w + w)) + (T k + T k))
  asd (k : Charges) :
    A k + (s + s) =
      T ![-1, k 0, k 0] + T ![-1, k 1, k 1] + T ![-1, k 2, k 2]

namespace Relations

variable {s : ℤ} {A M T : Charges → ℤ} (h : Relations s A M T)

include h

private lemma tri0 : T 0 = 0 := by
  have m := h.matter 0
  have e : (![0, 0, 0] : Charges) = 0 := by funext i; fin_cases i <;> rfl
  simp only [h.untwisted, Pi.zero_apply, e] at m
  omega

theorem tri (k : Charges) :
    T k = -4 * (k 0 + k 1 + k 2) := by
  let a : Charges := ![-1, 0, 0]
  let b : Charges := a ∘ Equiv.swap 0 1
  let c : Charges := a ∘ Equiv.swap 0 2
  let f : Charges →+ ℤ := {
    toFun := T
    map_zero' := h.tri0
    map_add' := fun _ _ => by rw [h.rotate, h.tri0, add_zero] }
  have dec : k = (-k 0) • a + (-k 1) • b + (-k 2) • c := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    fin_cases i <;> simp [c, b, a, Equiv.swap_apply_def]
  have sa : f a = 4 := by simpa [a, f, h.scalar] using h.anchor
  have sb : f b = f a := (h.triple a _).symm
  have sc : f c = f a := (h.triple a _).symm
  change f k = _
  conv_lhs => rw [dec]
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, sb, sc, sa]
  change -k 0 * 4 + -k 1 * 4 + -k 2 * 4 = _
  omega

theorem mat (k : Charges) :
    M k = -10 * k 0 - 20 * k 1 - 4 * k 2 := by
  have m := h.matter k
  simp [h.tri] at m
  omega

theorem asd_neg (k : Charges) :
    -A k = 8 * (k 0 + k 1 + k 2) - 10 := by
  have a := h.asd k
  simp [h.scalar, h.tri] at a
  omega

/-- Total and fixed dimensions. Also change to real charges here to keep cast
normalization and cleanup separate from the operator definitions. -/
theorem total (k : Charges) {a b c : ℝ}
    (ha : a = k 0) (hb : b = k 1) (hc : c = k 2) :
    ((-A k + M k : ℤ) : ℝ) = -10 - 2 * a - 12 * b + 4 * c ∧
      ((-A k + T k : ℤ) : ℝ) = -10 + 4 * (a + b + c) := by
  rw [ha, hb, hc, h.asd_neg k, h.mat k, h.tri k]
  push_cast
  constructor <;> ring

end Relations

end Yamabe.Index.ChargeFormula

end

end OAI
