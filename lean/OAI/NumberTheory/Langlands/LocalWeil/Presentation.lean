module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic

/-!
# The archimedean presentation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

section Lift

variable {G : Type*} [Monoid G] (f : ℂˣ →* G) (g : G)
  (hsq : absDegree K = 1 → g ^ 2 = f (-1))
  (hmul : absDegree K = 1 → ∀ z, g * f z = f (star z) * g)
  (hone : absDegree K = 2 → g = 1)

private theorem pos_ne_neg (h : absDegree K = 1) (z t) :
    ofComplex K z ≠ ofComplex K t * j K := by
  intro e
  have := congrArg (toGalois K) e
  rw [toGalois_ofComplex, map_mul, toGalois_ofComplex, toGalois_j, one_mul] at this
  exact AbsGal.archConj_ne_one h this.symm

include hsq hmul hone

theorem exists_archLift :
    ∃ p : LocalWeil K →* G, (∀ z, p (ofComplex K z) = f z) ∧ p (j K) = g := by
  have ex (w : LocalWeil K) : ∃ y, (∀ z, w = ofComplex K z → y = f z) ∧
      (absDegree K = 1 → ∀ z, w = ofComplex K z * j K → y = f z * g) := by
    induction w using arch_cases with
    | pos t =>
      exact ⟨f t, fun _ h => congrArg f (injective_ofComplex K h),
        fun h _ e => (pos_ne_neg K h _ _ e).elim⟩
    | neg h t =>
      exact ⟨f t * g, fun _ e => (pos_ne_neg K h _ _ e.symm).elim,
        fun _ _ e => by rw [injective_ofComplex K (mul_right_cancel e)]⟩
  let p w := (ex w).choose
  have hp (z) : p (ofComplex K z) = f z := (ex _).choose_spec.1 z rfl
  have hn (h : absDegree K = 1) (z) : p (ofComplex K z * j K) = f z * g := (ex _).choose_spec.2 h z rfl
  have one : p 1 = 1 := by simpa only [map_one] using hp 1
  have act (z) (w) : p (ofComplex K z * w) = f z * p w := by
    induction w using arch_cases with
    | pos t => rw [← map_mul, hp, hp, map_mul]
    | neg h t => rw [← mul_assoc, ← map_mul, hn h, hn h, map_mul, mul_assoc]
  have act' (w) : p (j K * w) = g * p w := by
    rcases absDegree_arch K with h | h
    · induction w using arch_cases with
      | pos t => rw [j_mul_ofComplex h, hn h, hp, hmul h]
      | neg _ t =>
        rw [← mul_assoc, j_mul_ofComplex h, mul_assoc, ← pow_two, j_sq h,
          act, hp, hn h, ← mul_assoc g, hmul h, mul_assoc, ← pow_two, hsq h]
    · rw [hone h, j_of_complex h, one_mul, one_mul]
  have mul (x y) : p (x * y) = p x * p y := by
    induction x using arch_cases with
    | pos t => rw [act, hp]
    | neg h t => rw [mul_assoc, act, act', hn h, mul_assoc]
  have hj : p (j K) = g := by simpa only [mul_one, one] using act' 1
  exact ⟨⟨⟨p, one⟩, mul⟩, hp, hj⟩

/-- The homomorphism out of an archimedean Weil group with prescribed values
on generators. -/
def archLift : LocalWeil K →* G :=
  (exists_archLift K f g hsq hmul hone).choose

@[simp] theorem archLift_ofComplex (z) :
    archLift K f g hsq hmul hone (ofComplex K z) = f z :=
  (exists_archLift K f g hsq hmul hone).choose_spec.1 z

@[simp] theorem archLift_j :
    archLift K f g hsq hmul hone (j K) = g :=
  (exists_archLift K f g hsq hmul hone).choose_spec.2

end Lift

variable {K}

/-- A homomorphism is continuous iff its restriction to ℂˣ is. -/
theorem continuous_arch_iff {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    (p : LocalWeil K →* G) :
    Continuous p ↔ Continuous (fun z => p (ofComplex K z)) := by
  refine ⟨fun hp => hp.comp (ofComplex K).continuous, fun hp => continuous_of_continuousAt_one p ?_⟩
  rw [← map_one (ofComplex K), ← (isOpenEmbedding_ofComplex K).continuousAt_iff]
  exact hp.continuousAt

/-- At a complex field, the isomorphism inverse to `ofComplex`. -/
def complexEquiv (h : absDegree K = 2) : LocalWeil K ≃ₜ* ℂˣ :=
  let e := MulEquiv.ofBijective (ofComplex K) ⟨injective_ofComplex K, surjective_ofComplex h⟩
  ⟨e.symm,
    (isOpenEmbedding_ofComplex K).isInducing.continuous_iff.mpr
      (continuous_id.congr fun x => (e.apply_symm_apply x).symm),
    (ofComplex K).continuous⟩

@[simp] theorem complexEquiv_symm_apply (h : absDegree K = 2) (z) :
    (complexEquiv h).symm z = ofComplex K z := by rfl

@[simp] theorem complexEquiv_ofComplex (h : absDegree K = 2) (z) :
    complexEquiv h (ofComplex K z) = z :=
  (complexEquiv h).apply_symm_apply z

@[simp] theorem ofComplex_complexEquiv (h : absDegree K = 2) (w : LocalWeil K) :
    ofComplex K (complexEquiv h w) = w :=
  (complexEquiv h).symm_apply_apply w

theorem index_ofComplex (h : absDegree K = 1) :
    (ofComplex K).toMonoidHom.range.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨j K, ?_, fun w => ?_⟩
  · intro hj
    have := (toGalois_eq_one_iff_arch K _).mpr hj
    rw [toGalois_j] at this
    exact AbsGal.archConj_ne_one h this
  · induction w using arch_cases with
    | pos z => exact .inr ⟨z, rfl⟩
    | neg _ z =>
      rw [mul_assoc, ← pow_two, j_sq h, ← map_mul]
      exact .inl ⟨_, rfl⟩

instance : (ofComplex K).toMonoidHom.range.FiniteIndex := by
  rcases absDegree_arch K with h | h
  · exact ⟨by rw [index_ofComplex h]; decide⟩
  · rw [(ofComplex K).toMonoidHom.range_eq_top_of_surjective (surjective_ofComplex h)]
    infer_instance

theorem range_ofComplex (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (ofComplex K).toMonoidHom.range = (toGalois K).toMonoidHom.ker :=
  Subgroup.ext fun w => (toGalois_eq_one_iff_arch K w).symm

instance : (ofComplex K).toMonoidHom.range.Normal := by
  rw [range_ofComplex]
  infer_instance

end OAI.NumberTheory.Langlands.LocalWeil
