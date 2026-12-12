module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtTwist

/-! # Type decomposition

Monomials in dz and d-bar-z diagonalize the twisting action, giving
dimension bounds and concrete formulas for bidegree decomposition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module Wirtinger
open Complex (I)
open scoped ComplexConjugate QuickTower

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {J : Type*} {x y : Ext E} {p q r n : ℤ}

omit [NormedSpace ℂ E] in
theorem basis_insert_lt [LinearOrder J] (b : Basis J ℂ (Cov E))
    {i : J} {s : Finset J} (hi : ∀ j ∈ s, i < j) :
    basis b (insert i s) = ι (b i) * basis b s := by
  have hn : i ∉ s := fun h => lt_irrefl _ (hi i h)
  rw [basis_sort, basis_sort, Finset.sort_insert _ (fun j h => (hi j h).le) hn]
  simp

/-- Number of holomorphic (`false`) or antiholomorphic (`true`) factors. -/
@[expose] def count (s : Finset (J ×ₗ Bool)) (j : Bool) : ℕ :=
  (s.filter fun k => (ofLex k).2 = j).card

theorem count_insert [DecidableEq (J ×ₗ Bool)] {s : Finset (J ×ₗ Bool)} {i : J ×ₗ Bool}
    (hi : i ∉ s) (j : Bool) :
    count (insert i s) j = count s j + if (ofLex i).2 = j then 1 else 0 := by
  rw [count, count, Finset.filter_insert]
  split <;> simp [hi]

theorem count_add_count (s : Finset (J ×ₗ Bool)) : count s false + count s true = s.card := by
  simpa [count] using s.card_filter_add_card_filter_not (fun k => (ofLex k).2 = false)

theorem count_le [Fintype J] (s : Finset (J ×ₗ Bool)) (j : Bool) : count s j ≤ Fintype.card J := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun k => (ofLex k).1) (by simp [Set.MapsTo]) ?_
  exact fun i hi k hk h => ofLex.injective (Prod.ext h
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm))

section Basis

variable [LinearOrder J] (b : Basis J ℂ E)

abbrev dzBasis (b : Basis J ℂ E) : Basis (Finset (J ×ₗ Bool)) ℂ (Ext E) :=
  basis (Cov.dzBasis b)

theorem twist_basis (c d : ℂ) (s : Finset (J ×ₗ Bool)) :
    twist c d (dzBasis b s) = (c ^ count s false * d ^ count s true) • dzBasis b s := by
  unfold dzBasis
  induction s using Finset.induction_on_min with
  | empty => simp [count]
  | insert k s hk ih =>
    have hn : k ∉ s := fun h => lt_irrefl _ (hk k h)
    rw [count_insert hn, count_insert hn, basis_insert_lt _ hk, map_mul, ih]
    obtain ⟨⟨i,_|_⟩, rfl⟩ := toLex.surjective k <;>
      simp [twist_ι_plus (Cov.isPlus_dz b _), twist_ι_minus (Cov.isMinus_bar_dz b _),
        smul_smul, mul_assoc, pow_succ, mul_comm, mul_left_comm]

theorem hasType_basis (s : Finset (J ×ₗ Bool)) :
    HasType (dzBasis b s) (count s false) (count s true) := by
  constructor
  · rw [← Nat.cast_add, count_add_count]
    exact hasDeg_basis _ _
  · simp [HasHDeg, twist_basis]

omit [LinearOrder J] in
private theorem repr_eigen {M : Type*} [AddCommGroup M] [Module ℂ M] (b : Basis J ℂ M)
    (T : M →ₗ[ℂ] M) (c : J → ℂ) (h : ∀ i, T (b i) = c i • b i) (x : M) (i : J) :
    b.repr (T x) i = c i * b.repr x i := by
  classical
  induction x using basis_induction b with
  | basis j =>
    by_cases he : j = i <;> simp [h, he]
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul a x hx => simp [hx, mul_left_comm]

theorem repr_twist (c d : ℂ) (x : Ext E) (s : Finset (J ×ₗ Bool)) :
    (dzBasis b).repr (twist c d x) s =
      (c ^ count s false * d ^ count s true) * (dzBasis b).repr x s :=
  repr_eigen _ (twist c d).toLinearMap _ (twist_basis b c d) x s

theorem repr_hproj (p : ℤ) (x : Ext E) (s : Finset (J ×ₗ Bool)) :
    (dzBasis b).repr (hproj p x) s =
      if p = count s false then (dzBasis b).repr x s else 0 := by
  rw [repr_eigen _ _ (fun s => if p = count s false then 1 else 0)]
  · split <;> simp
  · intro t; rw [(hasType_basis b t).hdeg.hproj_eq]; split <;> simp

theorem HasHDeg.of_repr_ne (hx : HasHDeg x p) {s : Finset (J ×ₗ Bool)}
    (hs : (dzBasis b).repr x s ≠ 0) : p = count s false := by
  by_contra hn
  apply hs
  rw [← hx.hproj_self, repr_hproj, ite_eq_right hn]

theorem hasHDeg_iff_repr :
    HasHDeg x p ↔ ∀ s, (dzBasis b).repr x s ≠ 0 → p = count s false := by
  refine ⟨fun hx _ => hx.of_repr_ne b, fun h => hproj_eq_self_iff.mp ?_⟩
  refine (dzBasis b).ext_elem fun s => ?_
  rw [repr_hproj]
  by_cases hs : (dzBasis b).repr x s = 0
  · simp [hs]
  · rw [ite_eq_left (h s hs)]

theorem repr_biproj (p q : ℤ) (x : Ext E) (s : Finset (J ×ₗ Bool)) :
    (dzBasis b).repr (biproj p q x) s =
      if p = count s false ∧ q = count s true then (dzBasis b).repr x s else 0 := by
  rw [repr_eigen _ _ (fun s => if p = count s false ∧ q = count s true then 1 else 0)]
  · split <;> simp
  · intro t; rw [(hasType_basis b t).biproj_eq]; split <;> simp

theorem HasType.of_repr_ne (hx : HasType x p q) {s : Finset (J ×ₗ Bool)}
    (hs : (dzBasis b).repr x s ≠ 0) : p = count s false ∧ q = count s true := by
  by_contra hn
  apply hs
  rw [← hx.biproj_self, repr_biproj, ite_eq_right hn]

theorem hasType_iff_repr :
    HasType x p q ↔ ∀ s, (dzBasis b).repr x s ≠ 0 → p = count s false ∧ q = count s true := by
  refine ⟨fun hx _ => hx.of_repr_ne b, fun h => biproj_eq_self_iff.mp ?_⟩
  refine (dzBasis b).ext_elem fun s => ?_
  rw [repr_biproj]
  by_cases hs : (dzBasis b).repr x s = 0
  · simp [hs]
  · rw [ite_eq_left (h s hs)]

end Basis

end Ext

/-- Chosen basis, using real finite dimensionality. -/
def complexFinBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] : Basis (Fin (finrank ℂ E)) ℂ E :=
  letI : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
  finBasis ℂ E

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {x y : Ext E} {p q n : ℤ}

theorem HasType.twist_eq (hx : HasType x p q) (c d : ℂ) :
    Ext.twist c d x = (c ^ p * d ^ q) • x := by
  let b := complexFinBasis E
  refine (dzBasis b).ext_elem fun s => ?_
  rw [repr_twist, map_smul, Finsupp.smul_apply]
  by_cases hs : (dzBasis b).repr x s = 0
  · simp [hs]
  · obtain ⟨hp,hq⟩ := hx.of_repr_ne b hs
    simp [hp,hq]

theorem HasHDeg.twist_eq (hx : HasHDeg x p) (c : ℂ) :
    Ext.twist c 1 x = c ^ p • x := by
  let b := complexFinBasis E
  refine (dzBasis b).ext_elem fun s => ?_
  rw [repr_twist, map_smul, Finsupp.smul_apply]
  by_cases hs : (dzBasis b).repr x s = 0
  · simp [hs]
  · simp [hx.of_repr_ne b hs]

theorem HasType.weil_eq (hx : HasType x p q) :
    weil x = I ^ (p-q) • x := by
  rw [weil, hx.twist_eq, zpow_sub₀ Complex.I_ne_zero, div_eq_mul_inv, ← inv_zpow, Complex.inv_I]

theorem hasType_iff_twist :
    HasType x p q ↔ ∀ c d, twist c d x = (c ^ p * d ^ q) • x := by
  refine ⟨HasType.twist_eq, fun h => ⟨?_, ?_⟩⟩
  · rw [HasDeg, ← twist_diag, h, zpow_add₀ (by norm_num)]
  · simp [HasHDeg, h]

theorem twist_bar (c d : ℂ) (x : Ext E) :
    twist c d (bar x) = bar (twist (conj d) (conj c) x) := by simp [bar_twist]

theorem HasType.bar (hx : HasType x p q) : HasType (bar x) q p := by
  rw [hasType_iff_twist]
  intro c d
  simp [twist_bar, hx.twist_eq, mul_comm]

theorem biproj_bar (p q : ℤ) (x : Ext E) : biproj p q (bar x) = bar (biproj q p x) := by
  induction x using pure_induction with
  | add => simp_all
  | pure r s x hx =>
    rw [hx.bar.biproj_eq, hx.biproj_eq]
    simp only [and_comm (a := p = s)]; split <;> simp

theorem HasType.pull_minus (hx : HasType x p q) {g : F →L[ℝ] E} (hg : IsMinus g) :
    HasType (Ext.pull g x) q p := by
  rw [hasType_iff_twist]
  intro c d
  rw [twist_pull_minus hg, hx.twist_eq, map_smul, mul_comm]

theorem biproj_pull_minus {g : E →L[ℝ] F} (hg : IsMinus g) (p q : ℤ) (x : Ext F) :
    biproj p q (pull g x) = pull g (biproj q p x) := by
  induction x using pure_induction with
  | add => simp_all
  | pure r s x hx =>
    rw [(hx.pull_minus hg).biproj_eq, hx.biproj_eq]
    simp only [and_comm (a := p = s)]; split <;> simp

theorem HasHDeg.bounds (hx : HasHDeg x p) (h : x ≠ 0) :
    0 ≤ p ∧ p ≤ finrank ℂ E := by
  let b := complexFinBasis E
  obtain ⟨s,hs⟩ : ∃ s, (dzBasis b).repr x s ≠ 0 := by
    by_contra! hn
    exact h ((dzBasis b).ext_elem fun s => by simp [hn])
  rw [hx.of_repr_ne b hs]
  simp
  simpa using count_le s false

theorem HasHDeg.eq_zero_of_neg (hx : HasHDeg x p) (hp : p < 0) : x = 0 :=
  Classical.byContradiction fun h => hp.not_ge (hx.bounds h).1

theorem HasHDeg.eq_zero_of_lt (hx : HasHDeg x p) (hp : finrank ℂ E < p) : x = 0 :=
  Classical.byContradiction fun h => hp.not_ge (hx.bounds h).2

theorem HasType.bounds (hx : HasType x p q) (h : x ≠ 0) :
    (0 ≤ p ∧ p ≤ finrank ℂ E) ∧ (0 ≤ q ∧ q ≤ finrank ℂ E) := by
  refine ⟨hx.hdeg.bounds h, hx.bar.hdeg.bounds fun hz => h ?_⟩
  rw [← bar_bar x, hz, map_zero]

theorem HasType.nonneg (hx : HasType x p q) (h : x ≠ 0) : 0 ≤ p ∧ 0 ≤ q :=
  ⟨(hx.bounds h).1.1,(hx.bounds h).2.1⟩

theorem HasType.eq_zero_of_neg (hx : HasType x p q) (hn : p < 0 ∨ q < 0) : x = 0 := by
  by_contra h
  have := hx.nonneg h
  omega

theorem HasType.eq_zero_of_lt (hx : HasType x p q)
    (hn : finrank ℂ E < p ∨ finrank ℂ E < q) : x = 0 := by
  by_contra h
  have := hx.bounds h
  omega

theorem sum_hproj_of_subset {s : Finset ℤ} (hs : Finset.Icc 0 (finrank ℂ E : ℤ) ⊆ s)
    (x : Ext E) : ∑ n ∈ s, hproj n x = x := by
  induction x using hdeg_induction with
  | add => simp_all [Finset.sum_add_distrib]
  | hom n x hx =>
    by_cases h : x = 0
    · simp [h]
    have hn := hs (Finset.mem_Icc.mpr (hx.bounds h))
    simp [hx.hproj_eq, hn]

theorem sum_hproj (x : Ext E) :
    ∑ n ∈ Finset.Icc 0 (finrank ℂ E : ℤ), hproj n x = x :=
  sum_hproj_of_subset (by exact fun _ h => h) x

theorem ext_hproj {x y : Ext E} (h : ∀ n, hproj n x = hproj n y) : x = y := by
  rw [← sum_hproj x, ← sum_hproj y]
  exact Finset.sum_congr rfl (fun n _ => h n)

theorem ext_biproj (h : ∀ p q, biproj p q x = biproj p q y) : x = y := by
  refine ext_proj fun n => ext_hproj fun p => ?_
  simpa [biproj_apply] using h p (n-p)

theorem HasDeg.sum_hproj (hx : HasDeg x n) : ∑ p ∈ Finset.Icc 0 n, Ext.hproj p x = x := by
  refine ext_hproj fun p => ?_
  by_cases hp : p ∈ Finset.Icc 0 n
  · simp [hproj_hproj, hp]
  · have hz := (hx.type_hproj p).eq_zero_of_neg (by simp only [Finset.mem_Icc] at hp; omega)
    simp [hproj_hproj, hp, hz]

@[elab_as_elim] theorem HasDeg.pure_induction {n : ℤ} {P : ∀ x : Ext E, HasDeg x n → Prop}
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) (hx.add hy))
    (pure : ∀ p x hx, HasType x p (n-p) → P x hx)
    {x} (hx : HasDeg x n) : P x hx := by
  have h (s : Finset ℤ) : ∃ hs, P (∑ p ∈ s, Ext.hproj p x) hs := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨_, pure 0 _ (hasDeg_zero _) (hasType_zero ..)⟩
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp]
      obtain ⟨_,ih⟩ := ih
      exact ⟨_, add _ _ _ _ (pure p _ (hx.hproj p) (hx.type_hproj p)) ih⟩
  specialize h (Finset.Icc 0 n)
  rw [hx.sum_hproj] at h
  exact h.choose_spec

theorem twist_zero_one (x : Ext E) : twist 0 1 x = hproj 0 x := by
  induction x using hdeg_induction with
  | add => simp_all
  | hom p x hx =>
    by_cases hp : p = 0
    · subst p; simp [hx.twist_eq, hx.hproj_self]
    · simp [hx.twist_eq, hx.hproj_eq, zero_zpow _ hp, Ne.symm hp]

theorem HasDeg.twist_one_zero (hx : HasDeg x n) :
    Ext.twist 1 0 x = Ext.hproj n x := by
  induction hx using HasDeg.pure_induction with
  | add => simp_all
  | pure p x _ hp =>
    rw [hp.twist_eq, hp.hdeg.hproj_eq]
    split
    · subst p; simp
    · simp [zero_zpow _ (show n-p ≠ 0 by omega)]

@[simp] theorem hproj_one_ι (ℓ : Cov E) : hproj 1 (ι ℓ) = ι (plus ℓ) := by
  rw [← (hasDeg_ι ℓ).twist_one_zero, twist_ι]; simp

@[simp] theorem hproj_zero_ι (ℓ : Cov E) : hproj 0 (ι ℓ) = ι (minus ℓ) := by
  rw [← twist_zero_one, twist_ι]; simp

theorem hasType_ι_one_zero (ℓ : Cov E) : HasType (ι ℓ) 1 0 ↔ IsPlus ℓ := by
  simp [hasType_iff, hasDeg_ι, ← hproj_eq_self_iff, plus_eq_self]

theorem hasType_ι_zero_one (ℓ : Cov E) : HasType (ι ℓ) 0 1 ↔ IsMinus ℓ := by
  simp [hasType_iff, hasDeg_ι, ← hproj_eq_self_iff, minus_eq_self]

theorem HasDeg.type_top (hx : HasDeg x (finrank ℝ E)) :
    HasType x (finrank ℂ E) (finrank ℂ E) := by
  induction hx using HasDeg.pure_induction with
  | add _ _ _ _ hx hy => exact hx.add hy
  | pure p x _ hp =>
    by_cases h : x = 0
    · simp [h]
    have hd : 2 * finrank ℂ E = finrank ℝ E := by simpa using finrank_mul_finrank ℝ ℂ E
    have := hp.bounds h
    have hp' : p = finrank ℂ E := by omega
    have hq : (finrank ℝ E : ℤ) - p = finrank ℂ E := by omega
    rwa [hq, hp'] at hp

end Ext
end OAI.NumberTheory.Transcendence.Analytic
