module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.UniformSpace.Pi

/-!
# Coefficientwise topology on series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y]

section
variable [TopologicalSpace R]

instance : TopologicalSpace (Series R α b) := .induced coeff inferInstance

def coeffHomeomorph : Series R α b ≃ₜ (BWord α b → R) where
  __ := coeffEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem continuous_coeff : Continuous (coeff : Series R α b → _) :=
  continuous_induced_dom

@[fun_prop] theorem continuous_get [Zero R] (l : List α) :
    Continuous (fun f : Series R α b => f l) := by
  by_cases h : b.Allows l.length
  · simp only [get, dite_eq_left h]
    exact (continuous_apply _).comp continuous_coeff
  · simp only [apply_long _ h]; exact continuous_const

theorem continuous_iff [Zero R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ l : List α, b.Allows l.length → Continuous (fun y => f y l) := by
  refine ⟨fun h l _ => (continuous_get l).comp h,
    fun h => continuous_induced_rng.mpr (continuous_pi fun w => ?_)⟩
  simpa [Function.comp_def] using h w w.isLe

instance [T2Space R] : T2Space (Series R α b) :=
  coeffHomeomorph.symm.t2Space

instance [CompactSpace R] : CompactSpace (Series R α b) :=
  coeffHomeomorph.symm.compactSpace

instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Series R α b) :=
  coeffHomeomorph.symm.totallyDisconnectedSpace

instance [DiscreteTopology R] [Finite α] : DiscreteTopology (TWords R α n) :=
  coeffHomeomorph.symm.discreteTopology

instance [Add R] [ContinuousAdd R] : ContinuousAdd (Series R α b) where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_coeff.comp continuous_fst).add (continuous_coeff.comp continuous_snd))

instance [Neg R] [ContinuousNeg R] : ContinuousNeg (Series R α b) where
  continuous_neg := continuous_induced_rng.mpr continuous_coeff.neg

instance [AddCommGroup R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Series R α b) := ⟨⟩

instance [TopologicalSpace S] [SMul S R] [ContinuousSMul S R] :
    ContinuousSMul S (Series R α b) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_coeff.comp continuous_snd))

instance [SMul S R] [ContinuousConstSMul S R] :
    ContinuousConstSMul S (Series R α b) where
  continuous_const_smul s := continuous_induced_rng.mpr (continuous_coeff.const_smul s)

instance [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (Series R α b) where
  continuous_mul := by
    refine continuous_iff.mpr fun l h => ?_
    simp only [mul_apply _ _ h]
    fun_prop

instance [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (Series R α b) := ⟨⟩

@[fun_prop] theorem continuous_of :
    Continuous (of : (List α → R) → Series R α b) :=
  continuous_induced_rng.mpr (continuous_pi fun w => continuous_apply w.val)

@[fun_prop] theorem continuous_aug [CommSemiring R] :
    Continuous (aug : Series R α b → R) := continuous_get []

@[fun_prop] theorem continuous_trunc [CommSemiring R] (h : b ≤ c) :
    Continuous (trunc h : Series R α c → _) := continuous_iff.mpr fun l hl => by
  simp only [trunc_apply _ _ hl]
  exact continuous_get _

@[fun_prop] theorem continuous_map [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ : R →+* S} (h : Continuous φ) : Continuous (map φ : Series R α b → _) := by
  rw [continuous_iff]; intro l _
  simp only [map_apply]
  exact h.comp (continuous_get _)

theorem continuous_iff_trunc [CommSemiring R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ n (h : Bound.fin n ≤ b), Continuous (fun y => trunc h (f y)) := by
  refine ⟨fun hf _ h => (continuous_trunc h).comp hf, fun hf =>
    continuous_iff.mpr fun l hl => ?_⟩
  simpa [Function.comp_def] using
    (continuous_get l).comp (hf _ (Bound.fin_le.mpr hl))

theorem continuous_linear_family [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M]
    {f : Y → TWords R α n} (hf : Continuous f)
    (g : Y → TWords R α n →ₗ[R] M)
    (hg : ∀ l : List α, l.length ≤ n → Continuous (fun y => g y (W l))) :
    Continuous (fun y => g y (f y)) := by
  have he y : g y (f y) = ∑ w : Word α n, f y w • g y (W w) := by
    conv_lhs => rw [← sum_W (f y)]
    simp only [map_sum, map_smul]
  simp only [he]
  exact continuous_finsetSum _ fun w _ => ((continuous_get _).comp hf).smul (hg _ w.isLe)

theorem continuous_linear [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] (g : TWords R α n →ₗ[R] M) :
    Continuous g := continuous_linear_family continuous_id (fun _ => g) (by intros; fun_prop)

theorem continuous_eval_family [CommSemiring R] [Finite α]
    [Semiring S] [Algebra R S] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S]
    {f : Y → TWords R α n} (hf : Continuous f)
    {x : Y → α → S} (hx : Continuous x)
    (hz : ∀ y (l : List α), n < l.length → (l.map (x y)).prod = 0) :
    Continuous (fun y => eval (x y) (hz y) (f y)) := by
  refine continuous_linear_family hf (fun y => (eval (x y) (hz y)).toLinearMap) ?_
  intro l _
  simp only [AlgHom.toLinearMap_apply, eval_W]
  fun_prop

theorem continuous_subst [CommSemiring R] [IsTopologicalSemiring R] [Finite α]
    {f : Y → Series R α b} (hf : Continuous f)
    {x : Y → α → Series R β b} (hx : Continuous x)
    (hz : ∀ y i, aug (x y i) = 0) :
    Continuous (fun y => subst (x y) (hz y) (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [trunc_subst, subst_fin]
  exact continuous_eval_family ((continuous_trunc _).comp hf)
    (continuous_pi fun i => (continuous_trunc _).comp ((continuous_apply i).comp hx)) _

section
variable [CommRing R] [IsTopologicalRing R]

theorem continuous_inverse_of_aug_one {f : Y → Series R α b} (hf : Continuous f)
    (ha : ∀ y, aug (f y) = 1) : Continuous (fun y => Ring.inverse (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp [inverse_eq_sum, ha]
  fun_prop

instance : IsTopologicalGroup (principal R α b) where
  continuous_inv := continuous_induced_rng.mpr
    (continuous_inverse_of_aug_one continuous_subtype_val (fun y => y.property))

end

instance [CommRing R] [CompactSpace R] [T2Space R] : CompactSpace (principal R α b) :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_aug continuous_const).isCompact

end

instance [UniformSpace R] : UniformSpace (Series R α b) :=
  UniformSpace.comap coeff inferInstance

instance [UniformSpace R] [CompleteSpace R] : CompleteSpace (Series R α b) := by
  apply IsUniformInducing.completeSpace
    (f := (coeff : Series R α b → _)) ⟨rfl⟩
  change IsComplete (Set.range (coeffEquiv : Series R α b ≃ _))
  rw [Set.range_eq_univ.mpr coeffEquiv.surjective]
  exact isClosed_univ.isComplete

end OAI.NumberTheory.Transcendence.Curves.Series
