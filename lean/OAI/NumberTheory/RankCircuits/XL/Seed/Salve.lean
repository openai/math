module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Might
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Twisting utilities for mirrors. -/
open North Filter
open scoped ComplexConjugate

variable {p : Nat.Primes}

private def polished (p : Nat.Primes) : ℚ_[p] →* ℤ_[p] where
  toFun x := ⟨x * p ^ (-x.valuation),by
    rcases eq_or_ne x 0 with rfl|h
    · simp
    rw [norm_mul,Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation h,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
    simp⟩
  map_one' := PadicInt.ext (by change _* _ = (1:ℚ_[p]); simp)
  map_mul' x y := PadicInt.ext (by
    change x*y* _ = (x * _) * (y * _)
    rcases eq_or_ne x 0 with rfl|a; simp
    rcases eq_or_ne y 0 with rfl|b; simp
    rw [Padic.valuation_mul a b,neg_add,zpow_add₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero)]
    ring)

/-- Rational polish: evaluate the leading residue. -/
@[no_expose] def lacquer (p : Nat.Primes) : ℚ →* ZMod p :=
  PadicInt.toZMod.toMonoidHom.comp ((polished p).comp (algebraMap _ _).toMonoidHom)

lemma lacquer_ne {x : ℚ} (hx : x ≠ 0) : lacquer p x ≠ 0 :=
  ((isUnit_iff_ne_zero.mpr hx).map _).ne_zero

lemma lacquer_residue {x : ℚ} (z : ℤ_[p]) (hz : (x : ℚ_[p]) = z) (u : ‖z‖ = 1) :
    lacquer p x = PadicInt.toZMod z := by
  change PadicInt.toZMod (polished p (x : ℚ_[p])) = _
  congr 1
  rw [hz]
  apply PadicInt.ext
  have v : Padic.valuation (z : ℚ_[p]) = 0 := by
    have nz : (z : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 from u ▸ one_ne_zero)
    change ‖(z : ℚ_[p])‖ = 1 at u
    rw [Padic.norm_eq_zpow_neg_valuation nz] at u
    exact neg_eq_zero.mp ((zpow_right_strictMono₀ (by exact_mod_cast p.prop.one_lt : (1:ℝ) < p)).injective (u.trans (zpow_zero _).symm))
  change (z : ℚ_[p]) * _ = z
  rw [v,neg_zero,zpow_zero,mul_one]

lemma lacquer_int {x : ℤ} (u : (x : ZMod p) ≠ 0) : lacquer p x = x := by
  rw [lacquer_residue (x : ℤ_[p]) (by simp),map_intCast]
  rw [← PadicInt.isUnit_iff,← residue_ne_iff,map_intCast]
  exact u

lemma lacquer_nat {x : ℕ} (u : (x : ZMod p) ≠ 0) : lacquer p x = x := by
  simpa using lacquer_int (p := p) (x := x) (by simpa)

variable {m : ℕ}

lemma char_spark [NeZero m] (χ : DirichletCharacter ℂ m) {x : ZMod m}
    (hx : IsUnit x) : Spark (χ x) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨orderOf y, orderOf_pos _, by rw [← map_pow, ← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; simp⟩

lemma char_bounded [NeZero m] (χ : DirichletCharacter ℂ m) (x : ZMod m) : ‖χ x‖ ≤ 1 := by
  by_cases u : IsUnit x
  · exact (char_spark χ u).norm.le
  simp [MulChar.map_nonunit χ u]

lemma spark_pair_mul {z w : ℂ} (a : Spark z) (b : Spark w) : Spark (z*w) := by
  obtain ⟨m,mp,me⟩ := a; obtain ⟨n,np,ne⟩ := b
  exact ⟨m*n, Nat.mul_pos mp np, by rw [mul_pow,pow_mul,me,mul_comm m n,pow_mul,ne]; simp⟩

/-- Twist multiplier on echoes. -/
def scarf [NeZero m] (χ : DirichletCharacter ℂ m) : MultWt where
  hom := χ.toMonoidHom.comp (Nat.castRingHom _).toMonoidHom
  bound n := char_bounded χ n

lemma scarf_apply [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) : scarf χ n = χ n := rfl

open Echo in
lemma organic_scarf [NeZero m] (χ : DirichletCharacter ℂ m) {E : Echo} (h : E ∈ organic) :
    twist (scarf χ) E ∈ organic := by
  rw [mem_organic] at *
  intro p
  rw [show part p (twist (scarf χ) E) = twist (scarf χ) (part p E) by
    ext; simp [part_apply,twist_apply]]
  refine finite_ind (P := fun F ↦ twist (scarf χ) F ∈ finitePart) (h p) ?_
    (by simp) (fun _ _ _ _ x y ↦ by rw [map_add]; exact finitePart.add_mem x y)
    (fun _ _ x ↦ by rwa [map_neg,finitePart.neg_mem_iff])
  intro a s
  rw [← Leaf.echo_twisted]
  by_cases u : IsUnit (a.n : ZMod m)
  · exact leaf_finite _ (spark_pair_mul (char_spark χ u) s)
  rw [Leaf.echo_zero]
  · exact finitePart.zero_mem
  simp [Leaf.twisted,scarf_apply,MulChar.map_nonunit χ u]

/-- Conventional Gauss sum. -/
def budSum (χ : DirichletCharacter ℂ p) : ℂ := gaussSum χ ZMod.stdAddChar

lemma budSum_mul {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    budSum χ * budSum χ⁻¹ = χ (-1) * p := by
  unfold budSum
  rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹, MulChar.inv_apply',
    mul_left_comm,gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar _)]
  simp

lemma budSum_ne {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    budSum χ ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (by simp [p.prop.ne_zero]) hχ (ZMod.isPrimitive_stdAddChar _)

lemma budSum_add {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (x : ZMod p) :
    ∑ y, χ y * ZMod.stdAddChar (x*y) = χ⁻¹ x * budSum χ := by
  rcases eq_or_ne x 0 with rfl|h
  · simp [MulChar.sum_eq_zero_of_ne_one hχ,MulChar.map_nonunit χ⁻¹ not_isUnit_zero]
  · simpa [gaussSum,AddChar.mulShift_apply,budSum,mul_comm x] using
      gaussSum_mulShift_eq χ ZMod.stdAddChar (Units.mk0 x h)

/-- A twist property of mirrors for sufficiently large primes in a set. -/
def Twirls (split : Nat.Primes → Prop) (E : Echo) (d : ℤ) (C : ℚ) (ε : ℂ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, split p → ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
    Mirror (Echo.twist (scarf χ) E) d (C * ((p:ℚ)^2) ^ d)
      (ε * χ (lacquer p C) * (budSum χ ^ 2 / p) ^ d)

namespace Twirls
variable {split : Nat.Primes → Prop} {E F : Echo} {d d' : ℤ} {C D : ℚ} {ε ε' : ℂ}

lemma zero : Twirls split 0 0 1 1 :=
  Eventually.of_forall fun p _ χ _ ↦ by
    simp; exact Mirror.zero

lemma add (a : Twirls split E d C ε) (b : Twirls split F d' D ε') :
    Twirls split (E+F) (d+d') (C*D) (ε*ε') := by
  filter_upwards [a,b] with p h k sp χ ne
  have pn : p.val ≠ 0 := p.prop.ne_zero
  rw [map_add,zpow_add₀ (by simp [pn]),map_mul,map_mul,zpow_add₀ (by simp [pn,budSum_ne ne])]
  convert (h sp χ ne).add (k sp χ ne) using 1 <;> ring

lemma neg (a : Twirls split E d C ε) :
    Twirls split (-E) (-d) C⁻¹ ε⁻¹ := by
  filter_upwards [a] with p h sp χ ne
  specialize h sp χ ne
  have cn : C ≠ 0 := left_ne_zero_of_mul h.pos.ne'
  have eq := map_mul χ (lacquer p C⁻¹) (lacquer p C)
  rw [← map_mul,inv_mul_cancel₀ cn,map_one,map_one] at eq
  rw [map_neg,zpow_neg,← mul_inv,eq_inv_of_mul_eq_one_left eq.symm,zpow_neg,← mul_inv,← mul_inv]
  exact h.neg
