module

public import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Devissage
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# From power sums to semisimplicity

Work directly on the dense subset. By Cayley–Hamilton and Vandermonde the local roots
are roots of the characteristic polynomial of the translation representation U.
That polynomial varies over B (semisimplify U). Thus as functions on our subset the
roots are integral over B. So is their sum f; extend this monic identity by continuity.
Now apply the integrality criterion.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

open _root_.Polynomial

variable {K G : Type} [Field K] [Group G]

/-! ### Power sums and characteristic roots -/

private theorem sums {U : FRep K G} (g : G) (v : U) (l : Dual K U)
    {n : ℕ} (b : Fin n → K)
    (h : ∀ j : ℕ, 1 ≤ j → l (U.ρ (g ^ j) v) = ∑ i, b i ^ j)
    (p : Polynomial K) :
    l ((aeval (U.ρ g) p) (U.ρ g v)) = ∑ i, p.eval (b i) * b i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, ← Finset.sum_add_distrib]
    simp only [eval_add, add_mul]
  | monomial j a =>
    rw [aeval_monomial, End.mul_apply, ← End.mul_apply ((U.ρ g) ^ j),
      ← pow_succ, ← map_pow]
    change l (a • U.ρ _ v) = _
    rw [map_smul, h _ (by omega), smul_eq_mul]
    simp only [Finset.mul_sum, pow_succ, eval_monomial, mul_assoc]

variable [CharZero K]

private theorem root {U : FRep K G} (g : G) (v : U) (l : Dual K U)
    {n : ℕ} (b : Fin n → K)
    (h : ∀ j : ℕ, 1 ≤ j → l (U.ρ (g ^ j) v) = ∑ i, b i ^ j)
    (i : Fin n) (hz : b i ≠ 0) :
    (U.charpoly g).eval (b i) = 0 := by
  classical
  let p := U.charpoly g
  let q := ∏ j with b j ≠ b i, (X - C (b j))
  let s := Finset.univ.filter fun j => b j = b i
  have z : ∑ _j ∈ s, p.eval (b i) * q.eval (b i) * b i = 0 := by
    have hp : aeval (U.ρ g) p = 0 := LinearMap.aeval_self_charpoly _
    have e := sums g v l b h (p * q)
    rw [map_mul, hp, zero_mul, LinearMap.zero_apply, map_zero] at e
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [eval_mul]
    split
    · rename_i h
      rw [h]
    · rename_i h
      have : q.eval (b j) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (i := j) (by simp [h]) (by simp)
      rw [this, mul_zero, zero_mul]
  have sn : (s.card : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, by simp [s]⟩).ne'
  have qn : q.eval (b i) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_eq_zero, sn, qn, hz, or_false, false_or]
    using z

/-! ### The characteristic polynomial lives over B -/

variable [TopologicalSpace K] [TopologicalSpace G] [IsTopologicalRing K]

local notation "B" => heart K G

omit [CharZero K] in
private theorem semisimplify (U : FRep K G) (c : U.IsContinuous) :
    ∃ V : FRep K G, V.IsContinuous ∧ V.Semisimple ∧ V.char = U.char := by
  induction U using ses_induction with
  | zero _ z => exact ⟨_, c, semisimple_of_dim_zero z, rfl⟩
  | step X U Z e s ih =>
    have e₀ := e.char
    obtain ⟨i, p, ex⟩ := e
    obtain ⟨V, d, t, h⟩ := ih (c.of_surjective p ex.surjective)
    exact ⟨_, (c.of_injective i ex.injective).prod d, s.semisimple.prod t,
      by rw [e₀, char_prod, h]⟩

private def ev (g : G) : B →+* K :=
  (Pi.evalRingHom _ g).comp (B).val.toRingHom

private theorem charpoly_mem (U : FRep K G) (c : U.IsContinuous) :
    ∃ p : Polynomial B, p.Monic ∧ ∀ g, p.map (ev g) = U.charpoly g := by
  obtain ⟨V, d, s, h⟩ := semisimplify U c
  let b := finBasis K V
  let M := Matrix.of fun i j => (⟨_, heart_coeff d s (b j) (b.coord i)⟩ : B)
  refine ⟨M.charpoly, M.charpoly_monic, fun g => ?_⟩
  have e : M.map (ev g) = LinearMap.toMatrix b b (V.ρ g) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [← Matrix.charpoly_map, e, LinearMap.charpoly_toMatrix, ← charpoly_eq_of_char_eq h]
  rfl

private theorem eval_cont {f : G → K} (c : Continuous f) (p : Polynomial B) :
    Continuous (aeval f p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h i => rw [map_add]; exact h.add i
  | monomial n a =>
    rw [aeval_monomial]
    exact (heart_cont a.property).mul (c.pow n)

variable [T2Space K]

/-! ### The integrality step -/

private theorem integral {f : G → K} (c : Continuous f)
    {D : Set G} (hd : Dense D) {n : ℕ} (b : Fin n → D → K)
    (e : ∀ x : D, f x = ∑ i, b i x)
    (p : Polynomial B) (m : p.Monic)
    (hp : ∀ i (x : D), (p.map (ev x.val)).eval (b i x) = 0) :
    IsIntegral B f := by
  -- On D, f is a sum of integral functions.
  let r : (G → K) →+* (D → K) := RingHom.pi fun x => Pi.evalRingHom _ x.val
  let := (r.comp (algebraMap B _)).toAlgebra
  have hb (i) : IsIntegral B (b i) := by
    refine ⟨p, m, funext fun x => ?_⟩
    change Pi.evalRingHom _ x _ = 0
    rw [hom_eval₂, eval₂_eq_eval_map]
    exact hp i x
  have hi : IsIntegral B (r f) := by
    have e' : r f = ∑ i, b i := funext fun x => by rw [Finset.sum_apply]; exact e x
    rw [e']
    exact IsIntegral.sum _ fun i _ => hb i
  -- The relation extends by density.
  obtain ⟨q, mq, hq⟩ := hi
  refine ⟨q, mq, ?_⟩
  have z : r (aeval f q) = 0 := by rw [aeval_def, hom_eval₂]; exact hq
  exact (eval_cont c q).ext_on hd continuous_const (fun g hg => congrFun z ⟨g, hg⟩)

/-- Semisimplicity of the translation representation under a local power-sums hypothesis. -/
theorem semisimple_powers [IsTopologicalGroup G] {f : G → K}
    (c : Continuous f) (h : FiniteTranslates f) (n : ℕ)
    {D : Set G} (hd : Dense D)
    (hp : ∀ g ∈ D, ∃ b : Fin n → K, (∀ i, b i ≠ 0) ∧
      ∀ j : ℕ, 1 ≤ j → f (g ^ j) = ∑ i, b i ^ j) :
    (translateRep h).Semisimple := by
  apply semisimple_of_integral h c
  obtain ⟨p, m, e⟩ := charpoly_mem _ (h.isContinuous_iff.mpr c)
  choose b bn bp using fun x : D => hp x x.property
  refine integral c hd (fun i x => b x i) ?_ p m ?_
  · intro x
    simpa only [pow_one] using bp x 1 le_rfl
  · intro i x
    rw [e]
    exact root _ h.vec (h.ev 1) (b x) (fun j hj =>
      (h.ev_one_ρ_vec _).trans (bp x j hj)) i (bn x i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
