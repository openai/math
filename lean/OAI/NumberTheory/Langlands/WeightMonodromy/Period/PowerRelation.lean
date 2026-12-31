module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Tests
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Module

/-!
# Integral cyclic powers basis

Take a basis of the span of projected power matrices over the coefficient DVR,
consisting of power matrices themselves. Use it for power tests.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Module Matrix

section

variable {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

private lemma scaled_retraction (N : Submodule R M) :
    ∃ (p : M →ₗ[R] N) (d : R), d ≠ 0 ∧ ∀ x : N, p x = d • x := by
  obtain ⟨n, b, c, f, a, h⟩ := N.smithNormalForm (finBasis R M)
  have ha (i) : a i ≠ 0 := fun he =>
    c.ne_zero i (Subtype.ext (by rw [h, he, zero_smul]; rfl))
  let d := ∏ i, a i
  choose g hg using show ∀ i, a i ∣ d from
    fun _ => Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let p := b.constr R (Function.extend f (fun i => g i • c i) 0)
  have hp : p.comp N.subtype = d • LinearMap.id := by
    refine c.ext (fun i => ?_)
    change p (c i) = d • c i
    rw [h, map_smul, Basis.constr_basis, f.injective.extend_apply, smul_smul, ← hg]
  exact ⟨p, d, Finset.prod_ne_zero_iff.mpr (fun i _ => ha i), fun x =>
    DFunLike.congr_fun hp x⟩

end

structure PowerRelation {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (v : ℕ → M) where
  I : Type
  [finite : Fintype I]
  e : I ↪ ℕ
  c : ℕ → I → R
  relation (j) : v j = ∑ i, c j i • v (e i)
  step (j i) : c (j+1) i = ∑ t, c j t * c (e t + 1) i
  dual (i) : ∃ f : M →ₗ[R] R, f (v (e i)) ≠ 0 ∧ ∀ t, t ≠ i → f (v (e t)) = 0

attribute [instance] PowerRelation.finite

lemma exists_powerRelation {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (v : ℕ → M) (T : M →ₗ[R] M) (hv : ∀ j, v (j+1) = T (v j)) :
    Nonempty (PowerRelation (R := R) v) := by
  let N := Submodule.span R (Set.range v)
  let w (j) : N := ⟨v j, Submodule.subset_span (Set.mem_range_self _)⟩
  have hs : Submodule.span R (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective N.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have : FinitePresentation R N := finitePresentation_of_finite ..
  obtain ⟨I, e, b, he⟩ := exists_basis_of_span_of_flat w hs
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite I
  let c j i := b.coord i (w j)
  have hr (j) : v j = ∑ i, c j i • v (e i) := by
    have := congrArg N.subtype (b.sum_repr (w j)).symm
    simp only [map_sum, map_smul, he] at this
    exact this
  have hinj : Function.Injective e := fun i j h => b.injective (by rw [he,he,h])
  refine ⟨⟨I, ⟨e, hinj⟩, c, hr, ?_, ?_⟩⟩
  all_goals simp only [Function.Embedding.coeFn_mk]
  · intro j i
    have hw : w (j+1) = ∑ t, c j t • w (e t + 1) := by
      apply N.subtype_injective
      simp only [map_sum, map_smul, w, Submodule.coe_subtype, hv]
      rw [hr j, map_sum]
      simp
    simpa only [map_sum, map_smul, smul_eq_mul, c] using congrArg (b.coord i) hw
  · intro i
    obtain ⟨p, d, hd, hp⟩ := scaled_retraction N
    have he' (t) : v (e t) = b t := by rw [he]
    refine ⟨(b.coord i).comp p, ?_, fun t ht => ?_⟩
    · rw [he', LinearMap.comp_apply, hp, map_smul]
      simp [hd]
    · rw [he', LinearMap.comp_apply, hp, map_smul]
      simp [ht]

private lemma matrix_dual {d : ℕ} {R : Type} [CommRing R] (f : BoxMat d R →ₗ[R] R) :
    ∃ r, ∀ M : BoxMat d R, r ⬝ᵥ M.vec = f M := by
  refine ⟨fun i => f (single i.2 i.1 1), fun M => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single M]
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  change f (single i j 1) * M i j = _
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  simp

variable {P : Spread}

/-- Power relation with all coefficient profiles. -/
lemma power_relation (hp : ∀ T : PowerTest P, T.Outcome) :
    ∃ t : PowerRelation (R := P.first.O) P.first.power, ∀ i,
      CodecTest.Profile P.first.codec (P.f * P.α) (fun j => t.c j i) := by
  let S := P.first
  obtain ⟨t⟩ := exists_powerRelation S.power (LinearMap.mulRight S.O S.Φ) (fun j => by
    rw [Sheet.power, pow_succ, ← mul_assoc]; rfl)
  refine ⟨t, fun i => ?_⟩
  obtain ⟨M, hM⟩ := (Set.finite_range t.e).bddAbove
  let m := max P.d (M+1)
  have lt (j) : t.e j < m :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (hM (Set.mem_range_self j))) (le_max_right ..)
  let e (i) : Fin m := ⟨_, lt i⟩
  have he : Function.Injective e := fun _ _ h => t.e.injective (congrArg Fin.val h)
  let c j := Function.extend e (t.c j) 0
  have eq (j i) : c j (e i) = t.c j i := he.extend_apply ..
  have hz (u) (hu : u ∉ Set.range e) (j) : c j u = 0 :=
    Function.extend_apply' _ _ _ hu
  obtain ⟨f, hi, hf⟩ := t.dual i
  obtain ⟨r, hr⟩ := matrix_dual f
  let T : PowerTest P := {
    m := m
    le_m := le_max_left ..
    a := e i
    c := c
    relation j := by
      refine (t.relation j).trans (Fintype.sum_of_injective e he _ _ ?_ ?_)
      · exact fun u hu => by rw [hz u hu, zero_smul]
      · exact fun u => by rw [eq]
    r := r
    dual_a := (hr _).trans_ne hi
    dual u hu := by
      by_cases h : u ∈ Set.range e
      · obtain ⟨w, rfl⟩ := h
        exact Or.inl ((hr _).trans (hf w (fun he => hu (congrArg e he))))
      · exact Or.inr (hz u h)
  }
  rw [show (fun j => t.c j i) = fun j => c j (e i) from funext (fun j => (eq j i).symm)]
  exact hp T

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
