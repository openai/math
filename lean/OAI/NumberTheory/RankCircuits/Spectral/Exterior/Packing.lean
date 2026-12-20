module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Tensors
public import Mathlib.NumberTheory.SumFourSquares

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open Matrix

private theorem four (x : ℤ) (h : 0 ≤ x) :
    ∃ u : Fin 4 → ℤ, ∑ r, u r ^ 2 = x := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares x.toNat
  refine ⟨![a,b,c,d], ?_⟩
  simp [Fin.sum_univ_succ, ← add_assoc]
  have := congrArg (Nat.cast (R := ℤ)) e
  push_cast [Int.toNat_of_nonneg h] at this
  exact this

/-- Ten slots at each pair. -/
abbrev Ten := (Fin 2 ⊕ Fin 4 ⊕ Fin 4)

private theorem block {x y m : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : |m| ≤ x*y) :
    ∃ a b : Ten → ℤ, ∑ r, a r ^ 2 = 2*x^2 ∧
      ∑ r, b r ^ 2 = 2*y^2 ∧ ∑ r, a r * b r = m := by
  have base : ∃ u v s t : ℤ, u^2 + s^2 ≤ 2*x^2 ∧ v^2 + t^2 ≤ 2*y^2 ∧ u*v+s*t=m := by
    by_cases hz : x*y = 0
    · have e : m = 0 := by simpa [hz] using hm
      exact ⟨0,0,0,0, by nlinarith, by nlinarith, by simp [e]⟩
    have px : 0 < x := lt_of_le_of_ne hx (Ne.symm (left_ne_zero_of_mul hz))
    have py : 0 < y := lt_of_le_of_ne hy (Ne.symm (right_ne_zero_of_mul hz))
    refine ⟨x, m/x, m%x, 1, ?_, ?_, ?_⟩
    · have h₁ := Int.emod_nonneg m px.ne'
      have h₂ := Int.emod_lt_of_pos m px
      nlinarith
    · obtain ⟨lo, hi⟩ := abs_le.mp hm
      rw [← mul_neg] at lo
      have l := Int.ediv_le_ediv px lo
      have u := Int.ediv_le_ediv px hi
      rw [Int.mul_ediv_cancel_left _ px.ne'] at l u
      nlinarith
    · rw [mul_one, add_comm, Int.emod_add_mul_ediv]
  obtain ⟨u,v,s,t,hx',hy',e⟩ := base
  obtain ⟨a,ha⟩ := four _ (sub_nonneg.mpr hx')
  obtain ⟨b,hb⟩ := four _ (sub_nonneg.mpr hy')
  refine ⟨Sum.elim ![u,s] (Sum.elim a 0), Sum.elim ![v,t] (Sum.elim 0 b), ?_⟩
  simp [Ten, Fintype.sum_sum_type, Fin.sum_univ_two, ha, hb, e]

variable {ι J : Type*} [Fintype ι] [Fintype J]

def gram (v : J → ι → ℤ) : Matrix ι ι ℤ := ∑ j, vecMulVec (v j) (v j)

omit [Fintype ι] in
theorem gram_apply (v : J → ι → ℤ) (i k) :
    gram v i k = ∑ j, v j i * v j k := by
  simp [gram, Matrix.sum_apply, vecMulVec_apply]

omit [Fintype ι] in
theorem gram_sym (v : J → ι → ℤ) : (gram v).IsSymm := by
  ext
  simp [gram_apply, mul_comm]

theorem gram_nonneg (v : J → ι → ℤ) (w) : 0 ≤ (gram v *ᵥ w) ⬝ᵥ w := by
  rw [gram, sum_mulVec, sum_dotProduct]
  refine Finset.sum_nonneg (fun j _ => ?_)
  rw [outer, smul_dotProduct, smul_eq_mul]
  exact mul_self_nonneg _

omit [Fintype ι] in
theorem gram_bound (v : J → ι → ℤ) (j i) : (v j i)^2 ≤ gram v i i := by
  rw [gram_apply, sq]
  exact Finset.single_le_sum (f := fun t => v t i * v t i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

/-- Cost per coordinate of packing buffer. -/
def padding (L : ι → ℕ) (i : ι) := 4 * Fintype.card ι * (L i)^2

variable [DecidableEq ι]

theorem pack (L : ι → ℕ) (M : Matrix ι ι ℤ)
    (sym : M.IsSymm) (small : ∀ i j, |M i j| ≤ (L i : ℤ) * L j) :
    ∃ v : ι × ι × Ten → ι → ℤ,
      gram v = (2 : ℤ) • M + diagonal (fun i => (padding L i : ℤ)) := by
  choose a b ha hb h using fun i j =>
    block (Int.natCast_nonneg _) (Int.natCast_nonneg _) (small i j)
  let δ (i k : ι) : ℤ := if i = k then 1 else 0
  let v : ι × ι × Ten → ι → ℤ :=
    fun (i,j,r) k => a i j r * δ i k + b i j r * δ j k
  refine ⟨v, ?_⟩
  ext k l
  have e i j : (∑ r : Ten, v (i,j,r) k * v (i,j,r) l) =
      M i j * δ i k * δ j l + M i j * δ i l * δ j k +
      2*(L i : ℤ)^2 * δ i k * δ i l + 2*(L j : ℤ)^2 * δ j k * δ j l := by
    rw [← h i j, ← ha i j, ← hb i j]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [v]
    ring
  rw [gram_apply]
  simp_rw [Fintype.sum_prod_type, e, Finset.sum_add_distrib]
  rw [Matrix.add_apply, Matrix.smul_apply]
  simp [δ, diagonal_apply, padding]
  rw [sym.apply k l]
  by_cases e : k = l
  · subst k; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; ring

theorem pack_neg (L : ι → ℕ) (u : ι → ℤ)
    (small : ∀ i, |u i| ≤ (L i : ℤ)) :
    ∃ v : ι × ι × Ten → ι → ℤ,
      gram v + (2 : ℤ) • vecMulVec u u = diagonal (fun i => (padding L i : ℤ)) := by
  have sym : (-vecMulVec u u).IsSymm := by ext; simp [vecMulVec_apply, mul_comm]
  have h i j : |(-vecMulVec u u) i j| ≤ (L i : ℤ) * L j := by
    rw [Matrix.neg_apply, abs_neg, vecMulVec_apply, abs_mul]
    exact mul_le_mul (small i) (small j) (abs_nonneg _) (Int.natCast_nonneg _)
  obtain ⟨v,e⟩ := pack L _ sym h
  refine ⟨v, ?_⟩
  rw [e, smul_neg]; abel

/-- Circuit: a bounded-size family containing the target vector and
realizing a diagonal gram prescribed by coordinate bounds alone. -/
abbrev PackSlots (ι : Type*) := Bool ⊕ (ι × ι × Ten)

theorem circuit (L : ι → ℕ) (u : ι → ℤ)
    (small : ∀ i, |u i| ≤ (L i : ℤ)) :
    ∃ v : PackSlots ι → ι → ℤ, v (.inl false) = u ∧
      gram v = diagonal (fun i => (padding L i : ℤ)) := by
  obtain ⟨v,e⟩ := pack_neg L u small
  refine ⟨Sum.elim (fun _ => u) v, rfl, ?_⟩
  rw [← e, gram, gram, Fintype.sum_sum_type, add_comm, two_smul]
  simp
  exact two_mul _

end OAI.NumberTheory.RankCircuits.Spectral.Exterior
