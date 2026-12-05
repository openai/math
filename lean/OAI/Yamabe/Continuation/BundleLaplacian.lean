module

public import OAI.Yamabe.Continuation.LaplaceIdentities
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianParallel
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianMaximum
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Compatibility

namespace OAI

/-! Laplace laws on associated bundles. -/

noncomputable section

namespace Yamabe.Continuation.ResolventProbe.Saturation

open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [Boundaryless X]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {B : Bundle X G} {g : Riemannian X} {A : Connection X G}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] in
private theorem square
    {P : VectorBundle X V} {D : VectorConnection X V} {x : X}
    (hP : P.RegularAt 2 x) (hD : P.SmoothConnectionAt 1 D x) (hg : IsGram (g x))
    {f : X → ℝ} (hf : SmoothAt 2 f x) (hfx : f x = 0) (hd : diff f x ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s, P.SmoothSectionAt 2 s x →
      P.laplacian g D (fun y => f y ^ 2 • s y) x = d • s x := by
  let v := gradient g f x
  have he : g x v = diff f x := hg.apply_inverse _
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, map_zero] at he
    exact hd he.symm
  refine ⟨2 * diff f x v, mul_pos (by norm_num) ?_, fun s hs => ?_⟩
  · rw [← he]
    exact hg.pos hv
  let t y := f y • s y
  have ht : P.SmoothSectionAt 2 t x := hs.smul hf
  have htx : t x = 0 := by simp only [t, hfx, zero_smul]
  have hdt : P.covariantDerivativeWithin D t univ x v = diff f x v • s x := by
    unfold t
    rw [Bundle.covariantDerivativeWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ hP.self
      (hf.of_le (by decide)) (hs.of_le (by decide)),
      hfx, zero_smul, zero_add]
    rfl
  simp_rw [pow_two, mul_smul]
  rw [show (fun y => f y • f y • s y) = f • t from rfl,
    Bundle.laplacian_smul hP hg hD hf ht, hfx, htx, zero_smul, smul_zero, zero_add, zero_add]
  exact congrArg ((2 : ℝ) • ·) hdt

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem maximum
    {P : VectorBundle X V} {D : VectorConnection X V} {x : X}
    (hP : P.RegularAt 2 x) (hD : P.SmoothConnectionAt 1 D x) (hg : IsGram (g x))
    (hh : P.SmoothFiberMetricAt 2 (fun _ => Gram.std V) x)
    (hd : P.gram.covariantDerivative (VectorConnection.gram D) (fun _ => Gram.std V) = 0)
    {k : ℕ} (s : Fin k → X → V) (hs : ∀ i, P.SmoothSectionAt 2 (s i) x)
    (hmax : ∀ y, ∑ i, ‖s i y‖ ^ 2 ≤ ∑ i, ‖s i x‖ ^ 2) :
    ∑ i, ⟪s i x, P.laplacian g D (s i) x⟫ ≤ 0 := by
  let f i y := Gram.std V (s i y) (s i y)
  have hf i : (1 : VectorBundle X ℝ).SmoothSectionAt 2 (f i) x :=
    (hh.1.clm_apply (hs i)).clm_apply (hs i)
  have hsum : SmoothAt 2 (∑ i, f i) x := by
    rw [show (∑ i, f i) = (fun y => ∑ i, f i y) from
      funext fun _ => Finset.sum_apply ..]
    exact Bundle.smoothSectionWithin_one.mp (Bundle.smoothSectionWithin_sum fun i _ => hf i)
  have hloc : IsLocalMax (∑ i, f i) x := by
    refine Eventually.of_forall fun y => ?_
    simpa only [Finset.sum_apply, f, Gram.std_apply,
      real_inner_self_eq_norm_sq] using hmax y
  have hl := laplacian_nonpos (Boundaryless.inside x) hg (hsum.of_le (by decide)) hloc
  have hadd : laplacian g (∑ i, f i) x = ∑ i, laplacian g (f i) x :=
    Bundle.laplacianWithin_sum uniqueDiffOnLeaves_univ (mem_univ _) Bundle.regularWithin_one (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
      (fun i _ => hf i)
  rw [hadd] at hl
  apply nonpos_of_mul_nonpos_right _ (show (0 : ℝ) < 2 by norm_num)
  rw [Finset.mul_sum]
  apply le_trans _ hl
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [f]
  rw [Bundle.laplacian_pair_self hP hD (hh.of_le (by decide)) (hd ▸ .rfl) (hs i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_add_of_nonneg_right ((hg.hom hh.isGram).nonneg _)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem associated_laws
    (hB : B.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : B.SmoothConnection 1 A)
    (σ : G →G (V ≃L[ℝ] V)) (ho : ∀ u v, ‖σ u v‖ = ‖v‖) :
    LaplacianLaws (B.push σ) ((B.push σ).laplacian g (Connection.push σ A)) := by
  have hP : (B.push σ).Regular 2 := (hB.push σ).of_le le_top
  have hD : (B.push σ).SmoothConnection 1 (Connection.push σ A) :=
    fun x => Bundle.SmoothConnectionWithin.push (hA x) σ (mem_univ _) uniqueDiffOnLeaves_univ (hB.of_le le_top x)
  refine {
    regular_bundle := hB.push σ
    ortho := fun x y => ho (B.frame x y)
    cnt := fun hs => Bundle.SmoothSection.laplacian hP (hg.of_le le_top) hD hs
    add := fun hs ht => Bundle.laplacian_add (hP _) (hD _) hs ht
    smul := fun _ => Bundle.laplacian_const_smul
    congr := fun _ => Bundle.laplacian_congr .rfl .rfl
    maximum := ?_
    sq := fun hf => square (hP _) (hD _) (hg.isGram _) hf }
  intro k s hs x
  have hi (a : G) (v w : V) : ⟪σ a v, σ a w⟫ = ⟪v, w⟫ :=
    (⟨(σ a).toLinearMap, ho a⟩ : V →ₗᵢ[ℝ] V).inner_map_map v w
  exact maximum (hP x) (hD x) (hg.isGram x)
    (Bundle.smoothFiberMetricWithin_of_invariant (.std V) (.of_forall fun _ => hi _))
    (Bundle.covariantDerivativeWithin_gram_equiv B A σ _ _ hi) s (fun i => hs i x)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] in
public theorem intertwine_lap
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A)
    (ρ : G →G (W ≃L[ℝ] W)) (σ : G →G (V ≃L[ℝ] V))
    (π : W →L[ℝ] V) (hp : ∀ u v, π (ρ u v) = σ u (π v))
    {s} (hs : (B.push ρ).SmoothSection 2 s) :
    (B.push σ).SmoothSection 2 (fun x => π (s x)) ∧
      (B.push σ).laplacian g (Connection.push σ A) (fun x => π (s x)) =
        fun x => π ((B.push ρ).laplacian g (Connection.push ρ A) s x) := by
  refine ⟨(Bundle.smoothSection_intertwiner_push hp).clm_apply hs, funext fun x => ?_⟩
  exact Bundle.laplacian_intertwine (hB.of_le le_top x) (hA x) hp (hs x)

end Yamabe.Continuation.ResolventProbe.Saturation

end

end OAI
