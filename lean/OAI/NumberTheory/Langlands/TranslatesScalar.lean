module

public import OAI.NumberTheory.Langlands.TranslatesDefs

/-!
# Translation span and scalar extension
-/

public section

namespace OAI.NumberTheory.Langlands

open Function TensorProduct

variable {k G l : Type} [Field k] [Field l] [Group G] {f u : G → k}

section

variable (l) [Algebra k l] (f)

private noncomputable def scalar :
    translateSpan f →ₗ[k] translateSpan (algebraMap k l ∘ f) := by
  let A : (G → k) →ₗ[k] (G → l) :=
    LinearMap.pi fun i => Algebra.linearMap k l ∘ₗ LinearMap.proj i
  have h : translateSpan f ≤
      ((translateSpan (algebraMap k l ∘ f)).restrictScalars k).comap A :=
    translateSpan_le.mpr fun g => rightTranslate_mem (algebraMap k l ∘ f) g
  exact (A ∘ₗ (translateSpan f).subtype).codRestrict
    ((translateSpan (algebraMap k l ∘ f)).restrictScalars k) fun u => h u.property

/-- Scalar extension on an arbitrary (even infinite) function space preserves
linear independence. -/
theorem independent_functions_map {ι X : Type} {v : ι → X → k}
    (h : LinearIndependent k v) :
    LinearIndependent l fun i => algebraMap k l ∘ v i := by
  refine linearIndependent_iff'.mpr fun s g hg i hi =>
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ =>
      linearIndependent_iff'.mp h s (φ ∘ g) ?_ i hi
  funext x
  have : ∑ j ∈ s, v j x • g j = 0 := by
    simp_rw [Algebra.smul_def]
    simpa only [Finset.sum_apply, Pi.smul_apply, comp_apply, smul_eq_mul, Pi.zero_apply,
      mul_comm] using congrFun hg x
  simpa only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, comp_apply,
    Pi.zero_apply, smul_eq_mul, mul_comm] using congrArg φ this

private theorem scalar_bij :
    Bijective (LinearMap.liftBaseChange l (scalar l f)) := by
  constructor
  · let b := Module.Free.chooseBasis k (translateSpan f)
    apply LinearMap.injective_of_linearIndependent (b.baseChange l).span_eq
    rw [comp_def _ (b.baseChange l)]
    simp_rw [Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, one_smul]
    apply LinearIndependent.of_comp (translateSpan (algebraMap k l ∘ f)).subtype
    change LinearIndependent l
      (fun i => algebraMap k l ∘ (((translateSpan f).subtype ∘ b) i))
    apply independent_functions_map
    exact b.linearIndependent.map_injOn _ (translateSpan f).subtype_injective.injOn
  · let Q := translateSpan (algebraMap k l ∘ f)
    let T := LinearMap.liftBaseChange l (scalar l f)
    have q : Q ≤ T.range.map Q.subtype := by
      refine translateSpan_le.mpr fun g => ⟨_, ⟨1 ⊗ₜ[k] (⟨_, rightTranslate_mem f g⟩ :
        translateSpan f), rfl⟩, ?_⟩
      rw [show T = LinearMap.liftBaseChange l (scalar l f) from rfl,
        LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    rintro ⟨x, hx⟩
    obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := q hx
    exact ⟨y, rfl⟩

private theorem iso (h : FiniteTranslates f) (h' : FiniteTranslates (algebraMap k l ∘ f)) :
    ((translateRep h).baseChange l).Iso (translateRep h') := by
  refine ⟨Representation.Equiv.mk
    (LinearEquiv.ofBijective _ (scalar_bij l f)) (fun g => ?_)⟩
  let T := LinearMap.liftBaseChange l (scalar l f)
  change T ∘ₗ ((translateRep h).ρ g).baseChange l =
    ((translateRep h').ρ g) ∘ₗ T
  apply LinearMap.ext
  intro x
  induction x with
  | add _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | tmul x u =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    dsimp only [T]
    rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, map_smul]
    rfl

private theorem fint :
    FiniteTranslates (algebraMap k l ∘ f) ↔ FiniteTranslates f := by
  unfold FiniteTranslates
  constructor
  · intro h
    let b := Module.Free.chooseBasis k (translateSpan f)
    have := Module.Finite.finite_basis ((b.baseChange l).map
      (LinearEquiv.ofBijective _ (scalar_bij l f)))
    exact Module.Finite.of_basis b
  · intro h
    exact Module.Finite.of_surjective _ (scalar_bij l f).surjective

private theorem coimm :
    algebraMap k l ∘ u ∈ translateSpan (algebraMap k l ∘ f) ↔ u ∈ translateSpan f := by
  constructor
  · obtain ⟨p, hp⟩ := (Algebra.linearMap k l).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap k l).injective)
    have H (x : G → l) (hx : x ∈ translateSpan (algebraMap k l ∘ f))
        (d : Module.Dual k l) : d ∘ x ∈ translateSpan f := by
      induction hx using Submodule.span_induction generalizing d with
      | zero =>
        rw [show d ∘ (0 : G → l) = 0 from funext fun _ => map_zero _]
        exact Submodule.zero_mem _
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [show d ∘ rightTranslate g (algebraMap k l ∘ f) = d 1 • rightTranslate g f from
          funext fun x => by
            change d (algebraMap k l (f (x * g))) = d 1 * f (x * g)
            rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]]
        exact Submodule.smul_mem _ _ (rightTranslate_mem _ _)
      | add x y _ _ a b =>
        rw [show d ∘ (x + y) = _ from funext fun _ => map_add d _ _]
        exact Submodule.add_mem _ (a d) (b d)
      | smul c x _ a => exact a (d ∘ₗ LinearMap.mul k l c)
    intro hu
    rw [← show p ∘ (algebraMap k l ∘ u) = u from
      funext fun g => LinearMap.congr_fun hp (u g)]
    exact H _ hu p
  · exact fun hu => (scalar l f ⟨u, hu⟩).property

end

theorem mem_translateSpan_map (i : k →+* l) :
    i ∘ u ∈ translateSpan (i ∘ f) ↔ u ∈ translateSpan f :=
  letI := i.toAlgebra
  coimm l f

theorem finiteTranslates_map (i : k →+* l) :
    FiniteTranslates (i ∘ f) ↔ FiniteTranslates f :=
  letI := i.toAlgebra
  fint l f

theorem FiniteTranslates.map (h : FiniteTranslates f) (i : k →+* l) :
    FiniteTranslates (i ∘ f) :=
  (finiteTranslates_map i).mpr h

theorem translateRep_map (h : FiniteTranslates f) (i : k →+* l) :
    ((translateRep h).map i).Iso (translateRep (h.map i)) :=
  letI := i.toAlgebra
  iso l f _ _

end OAI.NumberTheory.Langlands
