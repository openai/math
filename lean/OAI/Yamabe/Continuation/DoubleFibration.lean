module

public import OAI.Yamabe.Monopole.GaugeQuotients
public import OAI.Yamabe.Continuation.SphereCover
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.Yamabe.Continuation.PrincipalAction
public import OAI.Yamabe.Continuation.SobolevContraction
public import OAI.Yamabe.Continuation.EvenCohomology
public import OAI.Yamabe.RoundSphere.TopologicalSphere
import OAI.Yamabe.Gauge.OrbitSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
The group shape hypothesis `SphericalCover` holds for `GaugeGroup`.
-/

namespace OAI

noncomputable section

namespace Yamabe.Continuation.RationalCohomology

open Monopole Metric CoveringGaugeGroup
open scoped Quaternion

private theorem shape_of_dim (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) (h : Module.finrank ℝ V = n + 1) :
    Nonempty (sphere (0 : V) 1 ≃ₜ sphereEucl n) := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr h)
  exact ⟨e.repr.toHomeomorph.subtype (fun v =>
    by change v ∈ _ ↔ e.repr v ∈ _; simp)⟩

private def rearrange : CoveringGaugeGroup ≃ₜ* Sp1 × Sp1 × Sp1 × Circle where
  toFun x := (pr 0 x, pr 1 x, pr 2 x, last x)
  invFun y := CoveringGaugeGroup.mk ![y.1, y.2.1, y.2.2.1] y.2.2.2
  right_inv _ := rfl
  left_inv _ := CoveringGaugeGroup.ext (by intro i; fin_cases i <;> rfl) rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_mk (continuous_pi fun i => ?_) (by fun_prop)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd.fst

public theorem cover_gau : SphericalCover GaugeGroup := by
  let p : Sp1 × Sp1 × Sp1 × Circle →ₜ* GaugeGroup :=
    ⟨GaugeGroup.proj0.comp rearrange.symm.toMulEquiv.toMonoidHom,
      GaugeGroup.proj0_cover.continuous.comp rearrange.symm.continuous⟩
  have := GaugeGroup.proj0_ker_finite
  refine ⟨Sp1, Circle, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, p, GaugeGroup.proj0_surjective.comp rearrange.symm.surjective,
    ?_, shape_of_dim ℍ 3 (by rw [Quaternion.finrank_eq_four]),
    shape_of_dim ℂ 1 Complex.finrank_real_complex⟩
  exact Finite.of_injective (fun x => (⟨rearrange.symm x.val, x.property⟩ : GaugeGroup.proj0.ker))
    (fun _ _ h => Subtype.ext (rearrange.symm.injective (congrArg Subtype.val h)))

end Yamabe.Continuation.RationalCohomology

end

end OAI

namespace OAI

/-!
The gauge group acts on a double fibration over the configuration space and its quotient.
-/

namespace Yamabe.Continuation.RationalCohomology

open Monopole Gauge Manifolds Sobolev
open scoped ContinuousMap Yamabe.NormedInstances

private theorem inf_four : Infinite Yamabe.Sphere4 := by
  have h := isPathConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp))
    (0 : EuclideanSpace ℝ (Fin (4 + 1))) zero_le_one
  apply (h.isConnected.isPreconnected.infinite_of_nontrivial _).to_subtype
  obtain ⟨x, hx⟩ := h.nonempty
  have hx' : ‖x‖ = 1 := by simpa using hx
  refine ⟨x, hx, -x, by simpa, ?_⟩
  intro e
  have p : (2 : ℝ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  simpa [norm_smul, hx'] using congrArg norm p

sobDomain X

public theorem oddVanishes_orbitImage_of_diffeomorphicSphere
    (loop : ∀ (A : Type) [TopologicalSpace A] [Group A] [IsTopologicalGroup A],
      Nonempty (A ≃ₜ sphereEucl 3) → Acyclic (pathComponent (1 : Loop (Loop (Loop A)))))
    [CompactSpace X] [T2Space X] [HasSmoothBumps ⊤ X]
    {H E : Type} [TopologicalSpace H] [Space H] [Group H] [LieGroup H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : RoundSphere.TopologicalSphere X)
    (W : VectorBundle X (E × Spinor)) (hW : W.Regular ⊤)
    (m : ℕ) [HighOrder m] (U : Set (W.SobolevSections m)) (a : AffineAction H (W.SobolevSections m))
    (ha : a.Regular) (ho : IsOpen U) (hs : a.Stable U)
    (slices : ∀ z ∈ U, ∃ B, Nonempty (a.Slice z B))
    (mem : ∀ z : W.SobolevSections m, ((∃ x, Spinor.tri (z x).2 ≠ 0) ∧ ∃ x, Spinor.charged (z x).2 ≠ 0) →
      z ∈ U)
    (model : ∀ b : X, ∃ p : H →ₜ* GaugeGroup, HasLocalSections p ∧
      ∃ i : p.ker →ₜ* BasedMap b GaugeGroup, ∃ e : p.ker ≃ₕ BasedMap b GaugeGroup, ∀ x, e x = i x) :
    OddVanishes ↥(a.orbitProjection '' U) := by
  obtain ⟨e⟩ := h
  have := inf_four
  have : Infinite X := Infinite.of_injective _ e.symm.injective
  have := contract_matter W hW m U ho mem
  have := ha.metrizableSpace
  obtain ⟨P⟩ := principal_act a U hs slices
  let b : X := Classical.ofNonempty
  exact Principal.even loop P b ⟨e⟩ cover_gau (model b)

end Yamabe.Continuation.RationalCohomology

end OAI
