/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Saturation
public import OAI.NumberTheory.RankCircuits.Trop
public import OAI.NumberTheory.RankCircuits.NSA.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Scales

Growth classes, linearly ordered; least scale is for bounded/infinitesimal comparisons.
-/

def scaleSetoid : Setoid ℝˢ where
  r x y := (x ≼ₐ[y] 1) ∧ (y ≼ₐ[x] 1)
  iseqv := by
    constructor
    · intro x; trop
    · exact fun h => h.symm
    · intro x y z h j; trop


def horizonH : ℝˢ := horizonN

@[trop_trigger horizonH] theorem horizon_inf :
    0 < horizonH ∧ 1 ≺ horizonH := by
  unfold horizonH
  have h := horizonN_gt 0
  have p : (0 : ℝˢ) < horizonN := by standardize with h; exact_mod_cast h
  refine ⟨p,?_⟩
  rintro ⟨n,h⟩
  norm_num [abs_of_pos p] at h
  have b := horizonN_gt (2^n)
  standardize with h b
  exact not_le_of_gt b (by exact_mod_cast h)

@[trop_unfold] def BelowHorizon (x : ℝˢ) := 1 ≺ₐ[x] horizonH

/-- A polynomial scale, represented by a number ≥ 2 up to powers.
For sparse legality, scales run in the open interval below the horizon. -/
@[ext] structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale

def of (x : ℝˢ) (h : BelowHorizon x := by trop) : Scale :=
  ⟨Quotient.mk _ x, by
    let y := (Quotient.mk scaleSetoid x).out
    have r : (y ≼ₐ[x] 1) ∧ (x ≼ₐ[y] 1) :=
      @Quotient.exact _ scaleSetoid _ _ (Quotient.out_eq _)
    change BelowHorizon y; trop⟩

theorem of_eq_of {x y h k} :
    of x h = of y k ↔ (x ≼ₐ[y] 1) ∧ (y ≼ₐ[x] 1) :=
  Scale.ext_iff.trans Quotient.eq

instance : Bot Scale := ⟨of 2⟩

def v (G : Scale) : ℝˢ := by
  classical
  exact if G = ⊥ then 2 else max 2 |G.cls.out|

@[simp, trop_trigger v] theorem v_bot : v ⊥ = 2 := by simp [v]

variable {G H : Scale}

@[trop_trigger v] theorem two_le (G : Scale) : 2 ≤ G.v := by
  unfold v
  split
  · exact le_rfl
  · exact le_max_left ..


theorem below (G : Scale) : BelowHorizon G.v := by
  unfold v
  split
  · trop
  · trop [G.bound]

@[simp] theorem of_v (G : Scale) : of G.v G.below = G := by
  apply Scale.ext
  change Quotient.mk _ G.v = G.cls
  unfold v
  split
  · rename_i h
    rw [h]; rfl
  · exact (show _ = Quotient.mk _ G.cls.out by
      apply Quotient.sound
      change (_ ≼ₐ[_] 1) ∧ (_ ≼ₐ[_] 1)
      trop).trans (Quotient.out_eq _)

@[trop_trigger v] theorem v_of (x : ℝˢ) (h : BelowHorizon x) :
    ((of x h).v ≼ₐ[x] 1) ∧ (x ≼ₐ[(of x h).v] 1) :=
  of_eq_of.mp (of_v _)

instance : LE Scale := ⟨fun G H => G.v ≼ₐ[H.v] 1⟩
instance : LT Scale := ⟨fun G H => 1 ≺ₐ[G.v] H.v⟩

theorem le_def : G ≤ H ↔ G.v ≼ₐ[H.v] 1 := Iff.rfl
theorem lt_def : G < H ↔ 1 ≺ₐ[G.v] H.v := Iff.rfl

theorem eq_def : G = H ↔ (G.v ≼ₐ[H.v] 1) ∧ (H.v ≼ₐ[G.v] 1) := by
  rw [← of_eq_of (h:=G.below) (k:=H.below), of_v, of_v]

instance : LinearOrder Scale where
  le_refl G := by rw [le_def]; trop
  le_trans G H K := by simp only [le_def]; trop
  le_antisymm G H f g := eq_def.mpr ⟨f,g⟩
  le_total G H := by simp only [le_def]; trop
  lt := (· < ·)
  lt_iff_le_not_ge G H := by simp only [lt_def, le_def]; trop
  toDecidableLE _ _ := Classical.propDecidable _

instance : OrderBot Scale where
  bot_le G := by rw [le_def]; trop

instance : Inhabited Scale := ⟨⊥⟩

theorem v_strictMono : StrictMono v := by
  intro G H
  rw [lt_def]
  trop

@[trop_unfold] def Mod (G : Scale) (x : ℝˢ) : Prop := x ≼ₐ[G.v] 1
@[trop_unfold] def Tiny (G : Scale) (x : ℝˢ) : Prop := x ≺ₐ[G.v] 1

theorem of_le {x : ℝˢ} {h} : of x h ≤ G ↔ G.Mod x := by rw [le_def]; trop

theorem mod_iff {x : ℝˢ} : G.Mod x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := by
  unfold Mod Grow
  rw [abs_of_pos (by trop : 0 < G.v), max_eq_right G.two_le]
  simp

theorem tiny_iff {x : ℝˢ} : G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := by
  have p : 0 < G.v := by trop
  unfold Tiny Much Grow
  rw [abs_of_pos p, max_eq_right G.two_le, abs_one]
  simp [← one_div, lt_div_iff₀' (pow_pos p _)]

variable {x y : ℝˢ}

theorem Mod.mono (h : G.Mod x) (e : G ≤ H) : H.Mod x := by
  rw [le_def] at e; trop

theorem Tiny.mono (h : G.Tiny x) (e : H ≤ G) : H.Tiny x := by
  rw [le_def] at e; trop

theorem mod_one (G : Scale) : G.Mod 1 := by trop
theorem Tiny.mod (h : G.Tiny x) : G.Mod x := by trop
theorem Mod.mul (h : G.Mod x) (j : G.Mod y) : G.Mod (x*y) := by trop
theorem Tiny.mul_mod (h : G.Tiny x) (j : G.Mod y) : G.Tiny (x*y) := by trop


theorem mod_zero (G : Scale) : G.Mod 0 := by trop
theorem Mod.neg (h : G.Mod x) : G.Mod (-x) := by trop
theorem Mod.abs (h : G.Mod x) : G.Mod |x| := by trop
theorem Mod.add (h : G.Mod x) (j : G.Mod y) : G.Mod (x+y) := by trop
theorem Mod.sub (h : G.Mod x) (j : G.Mod y) : G.Mod (x-y) := by trop
theorem Mod.max (h : G.Mod x) (j : G.Mod y) : G.Mod (max x y) := by trop
theorem Mod.min (h : G.Mod x) (j : G.Mod y) : G.Mod (min x y) := by trop

theorem tiny_zero (G : Scale) : G.Tiny 0 := by trop
theorem Tiny.neg (h : G.Tiny x) : G.Tiny (-x) := by trop
theorem Tiny.abs (h : G.Tiny x) : G.Tiny |x| := by trop
theorem Tiny.add (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x+y) := by trop
theorem Tiny.sub (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (x-y) := by trop
theorem Tiny.max (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (max x y) := by trop
theorem Tiny.min (h : G.Tiny x) (j : G.Tiny y) : G.Tiny (min x y) := by trop

theorem Mod.pow (h : G.Mod x) (n : ℕ) : G.Mod (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mod_one G
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Scale

theorem grow_std (x : ℝ) : std x ≼ 1 := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  standardize
  simpa using h.le

@[trop_trigger std] theorem trop_std (x : ℝ) :
    (std x ≼ 1) ∧ (std x = 0 ∨ (1 ≼ std x)) := by
  refine ⟨grow_std x, ?_⟩
  have t := grow_std x⁻¹
  rw [std_inv] at t
  trop -triggers

theorem Scale.mod_std (G : Scale) (x : ℝ) : G.Mod (std x) := by trop

@[trop_trigger hsqrt] theorem trop_hsqrt (x : ℝˢ) :
    0 ≤ hsqrt x ∧ (hsqrt x)^2 = max x 0 := by
  standardize
  exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt'⟩

@[trop_trigger hnatCast] theorem trop_hnatCast (n : ℕˢ) :
    0 ≤ (n:ℝˢ) := by standardize; exact Nat.cast_nonneg _

theorem testable_iff_card (I : Obj) [HFinite I] :
    Testable I ↔ (hcard I : ℝˢ) ≼ₐ[horizonH] 1 := by
  have z : (hcard I : ℝˢ) ≼ₐ[horizonH] 1 ↔ ∃ n : ℕ, underN horizonN (hcard I) n := by
    unfold Grow
    rw [abs_of_pos horizon_inf.1, max_eq_right (by trop), abs_of_nonneg (trop_hnatCast _),
      abs_one]
    unfold horizonH
    apply exists_congr
    intro n
    standardize
    rw [mul_one, ← Nat.cast_pow, Nat.cast_le]
  rw [z]
  exact ⟨@Testable.card I,fun h => ⟨inferInstance,h⟩⟩

theorem testable_card (I : Obj) [Testable I] : (hcard I : ℝˢ) ≼ₐ[horizonH] 1 :=
  have : HFinite I := Testable.finite
  (testable_iff_card _).mp inferInstance

end OAI.NumberTheory.RankCircuits.NSA
attribute [trop_order_unfold] OAI.NumberTheory.RankCircuits.NSA.Scale
