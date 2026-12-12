module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Depth
import OAI.NumberTheory.Transcendence.Fields.Disjoint
import OAI.NumberTheory.Transcendence.Modularity.CNL.ReducedBaseChange

/-!
# Uniform contraction to a regular subring

An Izumi-type estimate by asymptotic fields. If a domain `R`
is finite over a compact Hausdorff regular local subring `A` of
characteristic zero, then for some constant `C`, whenever an ideal `I`
of `R` contracts to order `≥ C * n`, already `I` is contained in the extension of the `n`th power.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace Orders

open Function Filter IsLocalRing

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] [CharZero A]

namespace Scale

open IntermediateField

lemma relation {E : Type*} [Field E] [Algebra A E] {S : Scale}
    (hi : Injective (algebraMap A E)) {φ : (ℕ → A) →ₐ[A] E}
    (hφ : RingHom.ker φ = S.deep A)
    {ι : Type*} [Fintype ι] {y : ι → E}
    (hli : LinearIndependent A y) (hy : ∀ i, IsAlgebraic A (y i))
    (c : ι → ℕ → A) (he : ∑ i, φ (c i) * y i = 0) (i : ι) :
    c i ∈ S.deep A := by
  have := IsRegularLocalRing.isDomain A
  have := charZero_of_injective_algebraMap hi
  let K := FractionRing A
  let : Algebra K E := (IsFractionRing.lift hi).toAlgebra
  have : IsScalarTower A K E := .of_algebraMap_eq (fun x ↦
    (IsFractionRing.lift_algebraMap hi x).symm)
  let L := algebraicClosure K E
  have mem {x} : x ∈ L ↔ IsAlgebraic A x :=
    mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff A K E).symm
  let U := Subfield.closure (Set.range φ)
  have inc (a : A) : algebraMap A E a ∈ U := Subfield.subset_closure ⟨_, φ.commutes a⟩
  let F : IntermediateField K E := U.toIntermediateField fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A z
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (inc _) (inc _)
  have eq : F ⊓ L = ⊥ := by
    apply bot_unique
    rintro x ⟨hx, hxL⟩
    obtain ⟨b, hb, hb'⟩ := (mem.mp hxL).exists_integral_multiple
    rw [Algebra.smul_def] at hb'
    obtain ⟨a, ha⟩ := integral hφ (mul_mem (inc b) hx) hb'
    refine mem_bot.mpr ⟨algebraMap A K a / algebraMap A K b, ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ha,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hi).mpr hb)]
  have had : L.AlgebraicDisjoint F := by
    intro J z hz hm
    have : IsEmpty J :=
      ⟨fun j ↦ hz.transcendental j (mem_algebraicClosure_iff.mp (hm j))⟩
    exact algebraicIndependent_empty_type
  have hld := had.ld_of_ld_alg (by rw [eq]; exact LinearDisjoint.bot_right _)
  have hl := hld.li ((LinearIndependent.iff_fractionRing A K).mp hli) (fun j ↦ mem.mpr (hy j))
  have zero := Fintype.linearIndependent_iff.mp hl
    (fun j ↦ ⟨φ (c j), Subfield.subset_closure (Set.mem_range_self _)⟩) he i
  exact hφ.le (congrArg Subtype.val zero)

end Scale

section

-- As in Mathlib `Module.basisOfFiniteTypeTorsionFree`.
lemma scaled_basis (D M : Type*) [CommRing D] [IsDomain D] [AddCommGroup M]
    [Module D M] [Module.Finite D M] :
    ∃ (c : D) (ι : Type) (_ : Fintype ι) (y : ι → M), c ≠ 0 ∧ LinearIndependent D y ∧
      ∀ x : M, c • x ∈ Submodule.span D (Set.range y) := by
  classical
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := D) (M := M)
  obtain ⟨s, hs, h⟩ := exists_maximal_linearIndepOn D z
  let V := Submodule.span D (z '' s)
  have aux (i) : ∃ c : D, c ≠ 0 ∧ c • z i ∈ V := by
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨_, hi, rfl⟩⟩
    exact h i hi
  choose c hc hv using aux
  refine ⟨∏ i, c i, s, inferInstance, z ∘ Subtype.val, Finset.prod_ne_zero_iff.mpr
    (fun i _ ↦ hc i), hs, ?_⟩
  rw [Set.range_comp, Subtype.range_val]
  suffices (⊤ : Submodule D M) ≤ V.comap (LinearMap.lsmul D M (∏ i, c i)) from
    fun _ ↦ this trivial
  rw [← hz, Submodule.span_le, Set.range_subset_iff]
  intro i
  change (∏ j, c j) • z i ∈ V
  rw [Fintype.prod_eq_prod_compl_mul i, mul_smul]
  exact V.smul_mem _ (hv i)

lemma coefficients_pi {D M ι J : Type*} [CommRing D] [AddCommGroup M] [Module D M]
    [Fintype ι] {y : ι → M} {x : J → M}
    (h : ∀ j, x j ∈ Submodule.span D (Set.range y)) :
    ∃ c : ι → J → D, ∑ i, c i • (fun _ ↦ y i) = x := by
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun D).mp (h j)
  refine ⟨fun i j ↦ c j i, funext fun j ↦ ?_⟩
  rw [Finset.sum_apply]
  exact hc j

lemma finite_pi (D M J : Type*) [CommRing D] [AddCommGroup M] [Module D M]
    [Module.Finite D M] :
    Module.Finite (J → D) (J → M) := by
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := D) (M := M)
  have e : Submodule.span (J → D) (Set.range fun i (_ : J) ↦ z i) = ⊤ :=
    top_unique fun _ _ ↦ (Submodule.mem_span_range_iff_exists_fun _).mpr
      (coefficients_pi fun _ ↦ hz.ge trivial)
  constructor
  rw [← e]
  exact Submodule.fg_span (Set.finite_range _)

end

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra A R] [Module.Finite A R]

lemma contracted_deep {S : Scale} (J : Ideal (ℕ → R))
    (h : J.comap (algebraMap (ℕ → A) (ℕ → R)) ≤ S.deep A)
    {x} (hx : x ∈ J) (C : ℕ) :
    ∀ᶠ j in S.u, x j ∈ (maximalIdeal A ^ (C * S.n j)).map (algebraMap A R) := by
  have := finite_pi A R ℕ
  obtain ⟨q, hq, hq', hqA⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h
  let π := IsScalarTower.toAlgHom A (ℕ → R) q.ResidueField
  let φ := π.comp (IsScalarTower.toAlgHom A (ℕ → A) (ℕ → R))
  have hφ : RingHom.ker φ = S.deep A := by
    change (RingHom.ker (algebraMap (ℕ → R) q.ResidueField)).comap _ = _
    rwa [Ideal.ker_algebraMap_residueField]
  have hi : Injective (algebraMap A q.ResidueField) :=
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ Scale.const_eq_zero
      (hφ.le ((φ.commutes a).trans ha))
  let g := π.comp (Pi.constAlgHom A ℕ R)
  have hg : RingHom.ker g = ⊥ := by
    refine Ideal.eq_bot_of_under_eq_bot (R := A) (bot_unique fun a ha ↦ ?_)
    exact hi ((g.commutes a).symm.trans (ha.trans (map_zero _).symm))
  have := IsRegularLocalRing.isDomain A
  obtain ⟨b, ι, _, y, hb, hy, hb'⟩ := scaled_basis A R
  obtain ⟨c, hc⟩ := coefficients_pi (x := b • x) (fun j ↦ hb' (x j))
  have hd : ∀ i, c i ∈ S.deep A := by
    have hy' : LinearIndependent A (g ∘ y) := hy.map' g.toLinearMap (bot_unique fun _ h ↦ hg.le h)
    refine Scale.relation hi hφ hy'
      (fun i ↦ ((Algebra.IsIntegral.isIntegral (y i)).map g).isAlgebraic) c ?_
    have hz : π (b • x) = 0 :=
      (q.ker_algebraMap_residueField.ge (by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (hq hx)))
    rw [← hc, map_sum] at hz
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hz
    rw [Algebra.smul_def, map_mul]
    rfl
  have hbR : algebraMap A R b ≠ 0 := ne_zero_of_map
    (show g (algebraMap A R b) ≠ 0 by rw [g.commutes]; exact (map_ne_zero_iff _ hi).mpr hb)
  obtain ⟨k, hk⟩ := artin_rees (LinearMap.lsmul A R b)
    (by
      intro a a' h
      change b • a = b • a' at h
      rw [Algebra.smul_def, Algebra.smul_def] at h
      exact mul_left_cancel₀ hbR h)
    (maximalIdeal A)
  filter_upwards [eventually_all.mpr (fun i ↦ hd i (C+k))] with j hj
  change x j ∈ ((maximalIdeal A ^ (C * S.n j)).map (algebraMap A R)).restrictScalars A
  rw [← Ideal.smul_top_eq_map]
  apply hk
  change (b • x) j ∈ _
  rw [← hc, Finset.sum_apply]
  refine Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem_smul
    (Ideal.pow_le_pow_right ?_ (hj i)) (Submodule.mem_top (x := y i)))
  rw [add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (S.pos j)) _

variable (A R) in
/-- Contraction under a finite extension detects order up to a constant factor. -/
theorem uniform_contraction :
    ∃ C : ℕ, ∀ (n : ℕ) (I : Ideal R),
      I.comap (algebraMap A R) ≤ maximalIdeal A ^ (C * n) →
      I ≤ (maximalIdeal A ^ n).map (algebraMap A R) := by
  by_contra! h
  choose n I hc hI using h
  choose x hx hx' using fun i ↦ Set.not_subset.mp (hI i)
  have hn (i) : 0 < n i := Nat.pos_of_ne_zero fun e ↦ hI i (by simp [e, Ideal.map_top])
  let S : Scale := ⟨n, hn, Ultrafilter.of atTop⟩
  have hd : (Ideal.pi I).comap (algebraMap (ℕ → A) (ℕ → R)) ≤ S.deep A := by
    intro y hy C
    apply Ultrafilter.of_le atTop
    filter_upwards [eventually_ge_atTop C] with i hi
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ hi) (hc i (hy i))
  obtain ⟨i, hi⟩ := (contracted_deep _ hd (x := x) hx 1).exists
  rw [one_mul] at hi
  exact hx' i hi

end Orders

end OAI.NumberTheory.Transcendence.Modularity.CNL
