module

public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Foam

open Growth NSA
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale}

/-- Hyperreal presents residue. -/
def Matches (x : G.R) (a : ℝˢ) : Prop := x.val =ₐ[G.v] a

namespace Matches

theorem of_val (G : Scale) (x : G.R) : Matches x x.val := by unfold Matches; trop
theorem of_res (G : Scale) (a : ℝˢ) (h : G.Mod a) : Matches (G.res a) a := by
  unfold Matches
  rtrop only [h]

variable {x y s : G.R} {a b t : ℝˢ}

theorem mod (h : Matches x a) : G.Mod a := by unfold Matches at h; rtrop only [h]

theorem eq (h : Matches x a) : G.res a = x := by apply Scale.res_eq; unfold Matches at h; trop

theorem iff_le (h : Matches x a) (k : Matches y b) : x ≤ y ↔ a ≤ₐ[G.v] b := by
  rw [← h.eq, ← k.eq]
  exact Scale.res_le_iff h.mod k.mod

theorem iff_eq (h : Matches x a) (k : Matches y b) : x = y ↔ a =ₐ[G.v] b := by
  rw [← h.eq, ← k.eq]
  exact Scale.res_eq_iff h.mod k.mod

theorem iff_ale (h : Matches x a) (k : Matches y b) (m : Matches s t) :
    x ≤ₐ[s] y ↔ a ≤ₐ[t] b := by
  unfold Matches at *
  rtrop

theorem iff_aeq (h : Matches x a) (k : Matches y b) (m : Matches s t) :
    x =ₐ[s] y ↔ a =ₐ[t] b := by
  unfold Matches at *
  rtrop

theorem iff_grow (h : Matches x a) (k : Matches y b) (m : Matches s t)
    (side : ¬ G.Tiny b) :
    x ≼ₐ[s] y ↔ a ≼ₐ[t] b := by
  unfold Matches at *
  rtrop

theorem iff_much (h : Matches x a) (k : Matches y b) (m : Matches s t)
    (side : ¬ G.Tiny b) :
    x ≺ₐ[s] y ↔ a ≺ₐ[t] b := by
  unfold Matches at *
  rtrop

theorem add (h : Matches x a) (k : Matches y b) :
    Matches (x+y) (a+b) := by
  unfold Matches at *
  rtrop

theorem sub (h : Matches x a) (k : Matches y b) :
    Matches (x-y) (a-b) := by
  unfold Matches at *
  rtrop

theorem mul (h : Matches x a) (k : Matches y b) :
    Matches (x*y) (a*b) := by
  rw [← h.eq, ← k.eq, ← Scale.res_mul h.mod k.mod]
  exact of_res _ _ (by trop only [h.mod, k.mod])

theorem max (h : Matches x a) (k : Matches y b) :
    Matches (max x y) (max a b) := by
  unfold Matches at *
  rtrop

theorem min (h : Matches x a) (k : Matches y b) :
    Matches (min x y) (min a b) := by
  unfold Matches at *
  rtrop

theorem neg (h : Matches x a) :
    Matches (-x) (-a) := by
  unfold Matches at *
  rtrop

theorem abs (h : Matches x a) :
    Matches (|x|) (|a|) := by
  unfold Matches at *
  rtrop

theorem inv (h : Matches x a) (side : G.Mod a⁻¹) :
    Matches (x⁻¹) (a⁻¹) := by
  by_cases t : G.Tiny a
  · have e : a = 0 := by trop
    rw [← h.eq, e, Scale.res_zero, inv_zero, inv_zero, ←Scale.R.val_zero (G := G)]
    exact of_val _ _
  rw [← h.eq, ← Scale.res_inv h.mod t]
  exact of_res _ _ side

theorem div (h : Matches x a) (k : Matches y b) (side : G.Mod b⁻¹) :
    Matches (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv side)

theorem pow (h : Matches x a) (n : ℕ) : Matches (x^n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ←Scale.R.val_one (G := G)]
    exact of_val _ _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem sqrt (h : Matches x a) : Matches x.sqrt (hsqrt a) := by
  have m := h.mod
  rw [← h.eq, ← Scale.res_sqrt m]
  exact of_res _ _ (by trop)

theorem zero (G : Scale) : Matches (0 : G.R) (0) := by
  rw [← Scale.R.val_zero (G := G)]
  exact of_val _ _

theorem one (G : Scale) : Matches (1 : G.R) (1) := by
  rw [← Scale.R.val_one (G := G)]
  exact of_val _ _

theorem ofNat (G : Scale) (n : ℕ) [n.AtLeastTwo] : Matches (ofNat(n) : G.R) (ofNat(n)) := by
  rw [← Scale.R.val_ofNat (G := G)]
  exact of_val _ _

theorem natCast (G : Scale) (n : ℕ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_natCast (G := G)]
  exact of_val _ _

theorem intCast (G : Scale) (n : ℤ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_intCast (G := G)]
  exact of_val _ _

theorem ratCast (G : Scale) (n : ℚ) : Matches (n : G.R) n := by
  rw [← Scale.R.val_ratCast (G := G)]
  exact of_val _ _

theorem ofReal (G : Scale) (n : ℝ) : Matches (G.ofReal n) (std n) := by
  rw [← Scale.val_ofReal (G := G)]
  exact of_val _ _

end Matches

end OAI.NumberTheory.RankCircuits.Foam
