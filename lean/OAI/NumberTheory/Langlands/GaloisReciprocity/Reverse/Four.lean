module

public import OAI.NumberTheory.Langlands.TranslatesDefs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Algebra.Constructions
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# The obstruction already in degree 2

Double indicator of 1 on the Klein group. Inflating to a larger group doesn't
help. The coefficients are fractional, as seen directly by summing the four
characters. We also verify by determinant that no representation can have this
character (even on the larger group); this saves needing linear independence of
simple characters and decomposition into composition factors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

namespace Four

/-- The Klein four group, multiplicatively. -/
abbrev Klein := ℤˣ × ℤˣ

theorem card : Fintype.card Klein = 4 := by simp [Klein]

variable (K : Type) {G : Type} [Field K] [Group G]

/-- Twice the indicator at 1. -/
def twice (g : Klein) : K := if g = 1 then 2 else 0

/-- The properties in the four-group example. -/
structure Fractional [TopologicalSpace K] [TopologicalSpace G] (p : G →* Klein) :
    Prop where
  central : ∀ x y, twice K (p (x * y)) = twice K (p (y * x))
  cont : Continuous (twice K ∘ p)
  power_one : ∀ j : ℕ, twice K ((1 : Klein) ^ j) = 1 ^ j + 1 ^ j
  power_ne_one : ∀ g, g ≠ 1 → ∀ j : ℕ, twice K (g ^ j) = 1 ^ j + (-1) ^ j
  finite : FiniteTranslates (twice K ∘ p)
  dimension : finrank K (translateSpan (twice K ∘ p)) = 2 ^ 2
  regular : ∀ g, twice K g =
    (1 / 2) * LinearMap.trace K (Klein → K) (rightTranslate g)
  expansion : ∃ V : Klein → FRep K G,
    (∀ i, (V i).dim = 1) ∧ (∀ i, (V i).Simple) ∧ (∀ i, (V i).IsContinuous) ∧
    (Pairwise fun i j => ¬(V i).Iso (V j)) ∧
    ∀ g, twice K (p g) = ∑ i, (1 / 2) * (V i).char g
  not_char : ∀ X : FRep K G, X.char ≠ twice K ∘ p

private theorem sq_one (g : Klein) : g ^ 2 = 1 :=
  Prod.ext (Int.units_sq _) (Int.units_sq _)

private theorem powers (g : Klein) (h : g ≠ 1) (j : ℕ) :
    twice K (g ^ j) = 1 ^ j + (-1) ^ j := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Nat.even_or_odd j
  · erw [← two_mul, pow_mul g, sq_one]
    simp [pow_mul, twice, one_add_one_eq_two]
  · erw [pow_succ g, pow_mul g, sq_one, one_pow, one_mul]
    simp [pow_succ, pow_mul, twice, h]

variable [CharZero K]

private theorem span_twice : translateSpan (twice K) = ⊤ := by
  apply top_unique
  intro x _
  rw [← Finset.univ_sum_single x]
  refine (translateSpan _).sum_mem (fun g _ => ?_)
  have e : (Pi.single g (x g) : Klein → K) =
      (x g / 2) • rightTranslate (g⁻¹) (twice K) := by
    funext t
    by_cases h : t = g
    · subst t
      simp [rightTranslate_apply, twice]
    · simp [rightTranslate_apply, twice, mul_inv_eq_one, h]
  rw [e]
  exact (translateSpan _).smul_mem _ (rightTranslate_mem _ _)

private theorem regular (g : Klein) :
    twice K g = (1 / 2) * LinearMap.trace K (Klein → K) (rightTranslate g) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K Klein), Matrix.trace]
  have diag (x : Klein) :
      (LinearMap.toMatrix (Pi.basisFun K Klein) (Pi.basisFun K Klein)
        (rightTranslate g)) x x = (if g = 1 then 1 else 0 : K) := by
    rw [LinearMap.toMatrix_apply]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, rightTranslate_apply]
    simp [Pi.single_apply]
  simp only [Matrix.diag_apply, diag, Finset.sum_const, Finset.card_univ, card, twice]
  split <;> norm_num

/-! ### The four coefficients -/

private def sign (i : ℤˣ) : ℤˣ →* K :=
  if i = 1 then 1 else
    (Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ)

private def chi (i : Klein) : Klein →* K where
  toFun g := sign K i.1 g.1 * sign K i.2 g.2
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ring

omit [CharZero K] in
private theorem sign_neg (i : ℤˣ) : sign K i (-1) = (i : ℤ) := by
  obtain rfl|rfl := Int.units_eq_one_or i <;> norm_num [sign]

omit [CharZero K] in
private theorem sign_sum (g : ℤˣ) :
    ∑ i, sign K i g = if g = 1 then 2 else 0 := by
  rw [UnitsInt.univ]
  obtain rfl|rfl := Int.units_eq_one_or g <;> norm_num [sign_neg]

private theorem chi_sum (g : Klein) :
    twice K g = ∑ i, (1 / 2) * chi K i g := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  change twice K g = (1 / 2) * ∑ i, ∑ j, sign K i g.1 * sign K j g.2
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sign_sum]
  simp only [twice, Prod.ext_iff, Prod.fst_one, Prod.snd_one]
  by_cases h : g.1 = 1 <;> by_cases k : g.2 = 1 <;> norm_num [h, k]

private theorem distinguish {i j : Klein} (h : ∀ g, chi K i g = chi K j g) : i = j := by
  have e := h (-1, 1)
  have d := h (1, -1)
  simp [chi, sign_neg] at e d
  exact Prod.ext (Units.ext e) (Units.ext d)

/-! ### Direct obstruction: determinant -/

omit [CharZero K] in
private theorem trace_sq (A : Matrix (Fin 2) (Fin 2) K) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

variable (p : G →* Klein) (hp : Function.Surjective p)
include hp

private theorem not_char (X : FRep K G) : X.char ≠ twice K ∘ p := by
  intro e
  have dim : X.dim = 2 := by
    have h := congrFun e 1
    simp [twice] at h
    exact_mod_cast h
  have neg (g) (hg : p g ≠ 1) : X.det g = -1 := by
    have t : X.char (g ^ 2) = X.char g ^ 2 - 2 * X.det g := by
      let b := finBasisOfFinrankEq K X dim
      rw [FRep.char, LinearMap.trace_eq_matrix_trace K b,
        FRep.char, LinearMap.trace_eq_matrix_trace K b,
        sq, map_mul, LinearMap.toMatrix_mul, trace_sq, LinearMap.det_toMatrix]
      rfl
    rw [e, Function.comp_apply, Function.comp_apply, map_pow] at t
    have q : twice K (p g ^ 2) = 2 := by rw [sq_one, twice, ite_eq_left rfl]
    have r : twice K (p g) = 0 := ite_eq_right hg
    rw [q, r] at t
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination t
  obtain ⟨g, hg⟩ := hp (-1, 1)
  obtain ⟨t, ht⟩ := hp (1, -1)
  have e' := neg (g * t) (by rw [map_mul, hg, ht]; decide)
  rw [map_mul, neg g (by rw [hg]; decide), neg t (by rw [ht]; decide)] at e'
  norm_num at e'

theorem fractional [TopologicalSpace G] [TopologicalSpace K]
    (c : Continuous p) : Fractional K p := by
  obtain ⟨e⟩ := inflate p hp (twice K)
  refine ⟨fun x y => ?_, continuous_of_discreteTopology.comp c, ?_, powers K,
    e.finiteDimensional, ?_, regular K, ?_, not_char K p hp⟩
  · rw [map_mul, map_mul, mul_comm]
  · intro j
    erw [one_pow]
    simp [twice, one_add_one_eq_two]
  · rw [← e.finrank_eq, span_twice, finrank_top, finrank_fintype_fun_eq_card, card]
    rfl
  · refine ⟨fun i => line ((chi K i).comp p), fun i => dim_line _, fun i => simple_line _,
      ?_, ?_, ?_⟩
    · intro i
      exact (isContinuous_of_discrete (line (chi K i))).comp p c
    · intro i j ne h
      apply ne
      apply distinguish K
      intro x
      obtain ⟨g, rfl⟩ := hp x
      exact DFunLike.congr_fun (line_iso_line.mp h) g
    · intro g
      simp_rw [char_line]
      exact chi_sum K (p g)

end Four

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
