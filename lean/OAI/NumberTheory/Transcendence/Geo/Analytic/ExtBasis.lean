module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtGrading

/-! # Bases for cotangent exterior algebras

Explicit monomials, their grading and dimension bounds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {I : Type*}

/-- Reduce a linear property to basis vectors. -/
@[elab_as_elim] theorem basis_induction
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Basis I R M) {P : M → Prop}
    (basis : ∀ i, P (b i)) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : R) x, P x → P (c • x)) (x : M) : P x := by
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact basis i
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

namespace Cov

variable (b : Basis I ℝ E)

private def evalEquiv (b : Basis I ℝ E) : Cov E ≃ₗ[ℂ] (I → ℂ) where
  toFun ℓ i := ℓ (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := LinearMap.toContinuousLinearMap ((b.constr ℂ) f)
  right_inv f := funext (b.constr_basis ℂ f)
  left_inv ℓ := ContinuousLinearMap.coe_injective
    (b.ext (f₂ := ℓ.toLinearMap) (b.constr_basis ℂ (fun i => ℓ (b i))))

/-- Complexified dual basis. -/
def dual (b : Basis I ℝ E) : Basis I ℂ (Cov E) :=
  letI := FiniteDimensional.fintypeBasisIndex b
  Basis.ofEquivFun (evalEquiv b)

theorem repr_dual (ℓ : Cov E) (i : I) :
    (dual b).repr ℓ i = ℓ (b i) := by
  let := FiniteDimensional.fintypeBasisIndex b
  exact Basis.ofEquivFun_repr_apply (evalEquiv b) _ _

@[simp] theorem dual_basis (i j : I) [Decidable (i=j)] :
    dual b i (b j) = if i=j then 1 else 0 := by
  rw [← repr_dual, Basis.repr_self_apply]

theorem sum_dual [Fintype I] (ℓ : Cov E) :
    ∑ i, ℓ (b i) • dual b i = ℓ := by
  simpa only [repr_dual] using (dual b).sum_repr ℓ

theorem dual_apply (i : I) (x : E) :
    dual b i x = ↑(b.repr x i) := by
  classical
  let := FiniteDimensional.fintypeBasisIndex b
  conv_lhs => rw [← b.sum_repr x, map_sum]
  simp

end Cov

theorem finrank_cov : finrank ℂ (Cov E) = finrank ℝ E := by
  simpa using finrank_eq_card_basis (Cov.dual (finBasis ℝ E))

namespace Ext

variable {m n : ℕ}

/-- Wedge product of covectors. -/
def wedge (n : ℕ) : Cov E [⋀^Fin n]→ₗ[ℂ] Ext E :=
  (equiv E).symm.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ n)

@[simp] theorem equiv_wedge (v : Fin n → Cov E) :
    equiv E (wedge n v) = ExteriorAlgebra.ιMulti ℂ n v :=
  (equiv E).apply_symm_apply _

theorem wedge_def (v : Fin n → Cov E) :
    wedge n v = (List.ofFn fun i => ι (v i)).prod := by
  apply (equiv E).injective
  simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, Function.comp_def]

@[simp] theorem wedge_zero (v : Fin 0 → Cov E) : wedge 0 v = 1 := by simp [wedge_def]

theorem wedge_succ (v : Fin (n+1) → Cov E) :
    wedge (n+1) v = ι (v 0) * wedge n (fun i => v i.succ) := by
  simp [wedge_def]

@[simp] theorem wedge_one (v : Fin 1 → Cov E) : wedge 1 v = ι (v 0) := by simp [wedge_succ]

theorem wedge_mul_wedge (v : Fin m → Cov E) (w : Fin n → Cov E) :
    wedge m v * wedge n w = wedge (m+n) (Fin.append v w) := by
  apply (equiv E).injective
  rw [map_mul, equiv_wedge, equiv_wedge, equiv_wedge, ExteriorAlgebra.ιMulti_mul_ιMulti]

theorem hasDeg_wedge (v : Fin n → Cov E) : HasDeg (wedge n v) n := by
  induction n with
  | zero => simpa using (hasDeg_one (E := E))
  | succ n h =>
    rw [wedge_succ, Nat.cast_succ, add_comm (n:ℤ)]
    exact (hasDeg_ι _).mul (h _)

theorem map_wedge (f : Cov E →ₗ[ℂ] Cov F) (v : Fin n → Cov E) :
    map f (wedge n v) = wedge n (fun i => f (v i)) := by
  simp [wedge_def, map_list_prod, Function.comp_def]

theorem pull_wedge (g : E →L[ℝ] F) (v : Fin n → Cov F) :
    pull g (wedge n v) = wedge n (fun i => (v i).comp g) := by
  simp only [pull_def, map_wedge, pre_apply]

section

variable [LinearOrder I] (b : Basis I ℂ (Cov E))

/-- Exterior monomial basis with indexing set all subsets, in ascending order. -/
def basis (b : Basis I ℂ (Cov E)) : Basis (Finset I) ℂ (Ext E) :=
  b.ExteriorAlgebra.map (equiv E).symm.toLinearEquiv

theorem equiv_basis (s : Finset I) :
    equiv E (basis b s) = b.ExteriorAlgebra s := by simp [basis]

theorem basis_of_card {s : Finset I} (h : s.card = n) :
    basis b s = wedge n (fun i => b (s.orderEmbOfFin h i)) := by
  apply (equiv E).injective
  rw [equiv_basis, equiv_wedge, ExteriorAlgebra.basis_apply_ofCard b h]
  rfl

theorem basis_apply (s : Finset I) :
    basis b s = wedge s.card (fun i => b (s.orderEmbOfFin rfl i)) :=
  basis_of_card b rfl

theorem basis_sort (s : Finset I) :
    basis b s = (s.sort.map fun i => ι (b i)).prod := by
  rw [basis_apply, wedge_def]
  conv_rhs => rw [← Finset.listMap_orderEmbOfFin_finRange s rfl]
  rw [List.map_map, List.ofFn_eq_map]
  rfl

@[simp] theorem basis_empty : basis b ∅ = 1 := by simp [basis_sort]

@[simp] theorem basis_singleton (i : I) : basis b {i} = ι (b i) := by simp [basis_sort]

theorem hasDeg_basis (s : Finset I) : HasDeg (basis b s) s.card := by
  rw [basis_apply]; exact hasDeg_wedge _

theorem repr_proj (s : Finset I) (n : ℤ) (x : Ext E) :
    (basis b).repr (proj n x) s = if n = s.card then (basis b).repr x s else 0 := by
  induction x using basis_induction (basis b) with
  | basis t =>
    rw [(hasDeg_basis b t).proj_eq]
    by_cases h : t = s
    · subst t; split <;> simp
    · split <;> simp [h]
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]; split <;> simp
  | smul c x hx =>
    simp only [map_smul, Finsupp.smul_apply, hx]; split <;> simp

theorem HasDeg.repr_eq_zero {x : Ext E} {n : ℤ} (hx : HasDeg x n) (s : Finset I)
    (hne : (s.card : ℤ) ≠ n) : (basis b).repr x s = 0 := by
  rw [← hx.proj_self, repr_proj, ite_eq_right (Ne.symm hne)]

theorem hasDeg_iff_repr {x : Ext E} {n : ℤ} :
    HasDeg x n ↔ ∀ s : Finset I, (s.card : ℤ) ≠ n → (basis b).repr x s = 0 := by
  refine ⟨fun hx => hx.repr_eq_zero b, fun h => proj_eq_self_iff.mp ?_⟩
  refine (basis b).ext_elem fun s => ?_
  rw [repr_proj]; split
  · rfl
  · exact (h s (Ne.symm ‹_›)).symm

end

theorem finrank_ext : finrank ℂ (Ext E) = 2 ^ finrank ℝ E := by
  rw [finrank_eq_card_basis (basis (Cov.dual (finBasis ℝ E)))]
  simp

theorem HasDeg.eq_zero_of_lt {x : Ext E} {n : ℤ} (hx : HasDeg x n) (hn : finrank ℝ E < n) :
    x = 0 := by
  refine (basis (Cov.dual (finBasis ℝ E))).ext_elem fun s => ?_
  rw [hx.repr_eq_zero, map_zero]
  · rfl
  · have h : s.card ≤ finrank ℝ E := by simpa using s.card_le_univ
    omega

theorem HasDeg.bounds {x : Ext E} {n : ℤ} (hx : HasDeg x n) (h : x ≠ 0) :
    0 ≤ n ∧ n ≤ finrank ℝ E :=
  ⟨not_lt.mp (fun hn => h (hx.eq_zero_of_neg hn)), not_lt.mp (fun hn => h (hx.eq_zero_of_lt hn))⟩

theorem sum_proj_of_subset {s : Finset ℤ} (hs : Finset.Icc 0 (finrank ℝ E : ℤ) ⊆ s)
    (x : Ext E) : ∑ n ∈ s, proj n x = x := by
  induction x using homogeneous_induction with
  | add => simp_all [Finset.sum_add_distrib]
  | hom n x hx =>
    by_cases h : x = 0
    · simp [h]
    have hn := hs (Finset.mem_Icc.mpr (hx.bounds h))
    simp [hx.proj_eq, hn]

theorem sum_proj (x : Ext E) :
    ∑ n ∈ Finset.Icc 0 (finrank ℝ E : ℤ), proj n x = x :=
  sum_proj_of_subset (by exact fun _ h => h) x

theorem ext_proj {x y : Ext E} (h : ∀ n, proj n x = proj n y) : x = y := by
  rw [← sum_proj x, ← sum_proj y]
  exact Finset.sum_congr rfl (fun n _ => h n)

theorem span_wedge (n : ℕ) :
    Submodule.span ℂ (Set.range (wedge (E := E) n)) = piece n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨v,rfl⟩; exact hasDeg_wedge _
  intro x hx
  rw [← (mem_piece.mp hx).proj_self]
  clear hx
  induction x using basis_induction (basis (finBasis ℂ (Cov E))) with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | basis s =>
    rw [(hasDeg_basis _ _).proj_eq]
    split
    · rw [basis_of_card _ (show s.card = n by omega)]
      exact Submodule.subset_span ⟨_,rfl⟩
    · exact Submodule.zero_mem _

theorem piece_map_equiv (n : ℕ) :
    (piece n).map (equiv E).toLinearMap = ⋀[ℂ]^n (Cov E) := by
  rw [← span_wedge, ← ExteriorAlgebra.ιMulti_span_fixedDegree, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

/-- `HasDeg` gives the usual grading. -/
theorem hasDeg_iff_exteriorPower {x : Ext E} {n : ℕ} :
    HasDeg x n ↔ equiv E x ∈ ⋀[ℂ]^n (Cov E) := by
  rw [← piece_map_equiv]
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,h⟩
    have : y = x := (equiv E).injective h
    exact this ▸ (mem_piece.mp hy)

theorem range_ι : LinearMap.range (ι (E := E)) = piece 1 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ℓ, rfl⟩; exact hasDeg_ι _
  · rw [← Nat.cast_one, ← span_wedge, Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    rw [wedge_one]
    exact LinearMap.mem_range_self _ _

theorem HasDeg.exists_ι {x : Ext E} (hx : HasDeg x 1) : ∃ ℓ, ι ℓ = x := by
  change x ∈ LinearMap.range ι
  rw [range_ι]; exact hx

@[elab_as_elim] theorem HasDeg.wedge_induction {n : ℕ} {P : ∀ x : Ext E, HasDeg x n → Prop}
    (wedge : ∀ v, P _ (hasDeg_wedge v))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) (hx.add hy))
    (smul : ∀ c x hx, P x hx → P _ (hx.smul c))
    {x : Ext E} (hx : HasDeg x n) : P x hx := by
  let Q x := ∃ hx, P x hx
  have hs : x ∈ piece (↑n) := hx
  rw [← span_wedge] at hs
  suffices Q x from this.choose_spec
  clear hx
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨v,rfl⟩ := hx; exact ⟨_,wedge v⟩
  | zero => simpa using (show Q _ from ⟨_,smul 0 _ _ (wedge 0)⟩)
  | add x y _ _ hx hy =>
    obtain ⟨_,hx⟩ := hx
    obtain ⟨_,hy⟩ := hy
    exact ⟨_,add x y _ _ hx hy⟩
  | smul c x _ hx => obtain ⟨_,hx⟩ := hx; exact ⟨_,smul c x _ hx⟩

end Ext
end OAI.NumberTheory.Transcendence.Analytic
