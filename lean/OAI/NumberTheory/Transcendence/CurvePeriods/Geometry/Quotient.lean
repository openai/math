module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy

/-! # Quotient filtration

Construction of a quotient test family, additive for determinant
cost, preserving coefficient fields. We choose pivots on the kernel
and adjust all rows modulo pivots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {E : IntermediateField K L}


/-- Coordinates of an E-valued form in an E-valued basis also lie in E. -/
lemma repr_mem [Fintype J] (b : Basis J L (V →ₗ[K] L))
    (hb : ∀ j x, b j x ∈ E) {ℓ : V →ₗ[K] L} (hℓ : ∀ x, ℓ x ∈ E) (j : J) :
    b.repr ℓ j ∈ E := by
  let inc := Algebra.linearMap E L
  have hinj : Injective inc := (algebraMap E L).injective
  obtain ⟨p,hp⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P := inc.comp p
  have hfix (x : L) (hx : x ∈ E) : P x = x :=
    congrArg inc (DFunLike.congr_fun hp (⟨x,hx⟩ : E))
  have hm (x y : L) (hy : y ∈ E) : P (x * y) = P x * y := by
    rw [mul_comm x, mul_comm (P x)]
    exact map_smul P (⟨y,hy⟩ : E) x
  let c := fun j => P (b.repr ℓ j)
  have hc : ∑ i, c i • b i = ℓ := by
    ext x
    have hx := congrArg P (DFunLike.congr_fun (b.sum_repr ℓ) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, hfix _ (hℓ x)] at hx ⊢
    exact (Finset.sum_congr rfl (fun i _ => (hm _ _ (hb i x)).symm)).trans hx
  have := b.repr_sum_self c
  rw [hc] at this
  rw [congrFun this j]
  exact (p _).prop

lemma Pulls.spans {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hB : B.Spans) (hf : Injective f) : A.Spans := by
  refine top_unique ((hB.comp hf).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  have : A.flag (B.wt j) ≤ Submodule.span L (Set.range A.row) :=
    flag_le_iff.mpr fun i _ => Submodule.subset_span ⟨i,rfl⟩
  exact this (h j)

lemma pulls_left (A B : Tests K L V) : (A.append B).Pulls A LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inl i)

lemma pulls_right (A B : Tests K L V) : (A.append B).Pulls B LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inr i)

lemma Pulls.append {B C : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) (k : A.Pulls C f) :
    A.Pulls (B.append C) f := by
  rintro (i|i)
  · exact h i
  · exact k i

variable [Fintype J] {f : V →ₗ[K] W} {r : J → A.ι}

private lemma residual [FiniteDimensional K V] (hA : A.Spans) (hE : A.DefinedOver E)
    (hf : Surjective f) (hr : (A.restrict (LinearMap.ker f)).Optimal r) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      ((A.sub r).append (B.comp f)).Pulls A LinearMap.id := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let U := LinearMap.ker f
  let res := pre L U.subtype
  let b := hr.isBasis.basis
  let lift := b.constr L (A.row ∘ r)
  have hL (ℓ) : res (lift ℓ) = ℓ := by
    have : res.comp lift = LinearMap.id := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, show lift (b j) = A.row (r j) from Basis.constr_basis _ _ _ _]
      exact (hr.isBasis.basis_apply j).symm
    exact DFunLike.congr_fun this ℓ
  let R := LinearMap.id - lift.comp res
  have hR (ℓ) : res (R ℓ) = 0 := by
    change res (ℓ - lift _) = 0
    rw [map_sub, hL, sub_self]
  let q := (pre L g).comp R
  have hq (ℓ) : (q ℓ).comp f = ℓ - lift (res ℓ) := by
    ext x
    have hm : g (f x) - x ∈ U := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
    have hm' : R ℓ (g (f x) - x) = 0 :=
      DFunLike.congr_fun (hR ℓ) ⟨_,hm⟩
    rw [map_sub, sub_eq_zero] at hm'
    exact hm'
  have hflag (j) : lift (res (A.row j)) ∈ (A.sub r).flag (A.wt j) := by
    unfold lift
    rw [Basis.constr_apply_fintype]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : b.equivFun (res (A.row j)) i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem_flag_of_le (A := A.sub r) (i := i) (hr.wt_le hi))
  let B : Tests K L W :=
    { ι := A.ι
      row := q ∘ A.row
      wt := A.wt }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change Submodule.span L (Set.range (q ∘ A.row)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hA, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro ℓ
    refine ⟨ℓ.comp f, pre_injective L hf ?_⟩
    have hm : res (ℓ.comp f) = 0 := by
      ext x
      change ℓ (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.prop, map_zero]
    rw [pre_apply, hq, hm, map_zero, sub_zero]
    rfl
  · intro j y
    change A.row j (g y) - lift (res (A.row j)) (g y) ∈ E
    apply E.sub_mem (hE _ _)
    unfold lift
    rw [Basis.constr_apply_fintype, LinearMap.sum_apply]
    have hb (i) (x) : b i x ∈ E := by
      rw [show b i = _ from hr.isBasis.basis_apply i]
      exact hE _ _
    refine E.sum_mem fun i _ => ?_
    exact E.mul_mem (repr_mem b hb (ℓ := res (A.row j)) (fun x => hE j x) i) (hE (r i) _)
  · intro j
    change (q (A.row j)).comp f ∈ A.flag (A.wt j)
    rw [hq]
    exact Submodule.sub_mem _ (A.row_mem_flag _) ((A.pulls_sub r).mem (hflag j))
  · intro j
    have he : A.row j = (q (A.row j)).comp f + lift (res (A.row j)) := by
      rw [hq, sub_add_cancel]
    change A.row j ∈ _
    rw [he]
    exact Submodule.add_mem _ (((A.sub r).append (B.comp f)).row_mem_flag (Sum.inr j))
      (((A.sub r).pulls_left (B.comp f)).mem (hflag j))

/-- A quotient with additive cost and over the same coefficients. -/
lemma exists_quotient [FiniteDimensional K V] [FiniteDimensional K W]
    (hA : A.Spans) (hE : A.DefinedOver E) (hf : Surjective f) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      (A.restrict (LinearMap.ker f)).cost + B.cost = A.cost := by
  obtain ⟨r,hr⟩ := (hA.restrict (LinearMap.ker f)).exists_optimal
  obtain ⟨B,hB,hBE,hAB,hC⟩ := residual hA hE hf hr
  refine ⟨B,hB,hBE,hAB, le_antisymm (hAB.cost_surjective hA hB hf) ?_⟩
  obtain ⟨s,hs⟩ := hB.exists_optimal
  let T := (A.sub r).append ((B.sub s).comp f)
  have hp : T.Pulls A LinearMap.id := by
    have h1 : T.Pulls (A.sub r) LinearMap.id := pulls_left _ _
    have h2 : T.Pulls ((B.sub s).comp f) LinearMap.id := pulls_right _ _
    have h3 : T.Pulls (B.comp f) LinearMap.id := Pulls.of_comp
      ((h2.trans ((B.sub s).pulls_comp f)).trans hs.pulls)
    exact (h1.append h3).trans hC
  have hT := hp.spans hA injective_id
  apply le_trans (hp.cost_id hT hA)
  let e : Fin (finrank K f.ker) ⊕ Fin (finrank K W) ≃ T.ι := Equiv.refl _
  let : Fintype T.ι := Fintype.ofEquiv _ e
  have hc : Fintype.card T.ι = finrank K V := (Fintype.card_congr e).symm.trans (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top, add_comm])
  exact le_of_eq (calc
    T.cost = ∑ i, T.wt i := hT.cost_eq_sum hc
    _ = ∑ i, T.wt (e i) := (e.sum_comp T.wt).symm
    _ = (∑ i, A.wt (r i)) + ∑ i, B.wt (s i) :=
      Fintype.sum_sum_type (Sum.elim (A.wt ∘ r) (B.wt ∘ s))
    _ = _ := congrArg₂ (· + ·) hr.sum_eq hs.sum_eq)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
