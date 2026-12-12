module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ChordInterpolation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pasting two families close in UL
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

variable [CuspComparison.{v}] [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
  {B : ∀ i, Form (X i)}
  {A K : ∀ i, ℂ → X i} {f : ℂ → UL U o}

open scoped Manifold unitInterval

lemma rope (hB : ∀ i, (B i).Local) (b : Bool) {g} (hg : Good g)
    (hA : Tow A f) (hK : Tow K f) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, Tow G f ∧ (∀ i, EqOn (G i) (K i) (frontier patch)) ∧
      ∀ᶠ i in U, (B i).faceJ b g (G i) ≤ (B i).faceJ b g (A i) + ε := by
  obtain ⟨M,hM⟩ := hA.lip
  obtain ⟨N,hN⟩ := hK.lip
  obtain ⟨s,sub,hs,change⟩ := can_change.{v} b hg (max M N + 1) hε
  -- Cf. MeromorphicJets.cutoff.
  obtain ⟨r,off,on,hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    (n := ⊤) hs.isClosed_compl isClosed_frontier (disjoint_compl_left.mono_right sub)
  obtain ⟨L,hL⟩ := (contMDiff_iff_contDiff.mp r.contMDiff).contDiffOn.exists_lipschitzOnWith
    (by simp) convex_patch isCompact_patch
  let t (z) : I := ⟨r z,hr z⟩
  let G (i) (z) := chord (A i z) (K i z) (t z)
  have ev : ∀ᶠ i in U, LipschitzOnWith (max M N + 1) (G i) patch := by
    have : CompactSpace (patch : Set ℂ) := isCompact_iff_compactSpace.mp isCompact_patch
    have ht : LipschitzOnWith (L+1) t patch := hL.weaken (le_self_add)
    have pos : (0:ℝ) < (↑((L+1)⁻¹) : ℝ) := by positivity
    filter_upwards [hM,hN,hA.limC.eventually_lt hK.limC (r := (↑((L+1)⁻¹) : ℝ))
      (fun _ => by rw [dist_self]; exact pos)] with i hm hn small
    refine (fuse_lip (hm.weaken (le_max_left M N)) (hn.weaken (le_max_right M N)) ht
      (d := (L+1)⁻¹) (fun z hz => (small ⟨z,hz⟩).le)).weaken ?_
    rw [mul_inv_cancel₀ (by positivity)]
  refine ⟨G,⟨⟨_,ev⟩,?_⟩,?_,?_⟩
  · intro z hz
    simpa using (hA.point z hz).chord (hK.point z hz) (tendsto_const_nhds (x := t z))
  · intro i z hz
    have eq := (on.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
    dsimp only [G]
    rw [show t z = 1 from Subtype.ext eq, chord_one]
  · filter_upwards [ev,hA.thick_ev] with i hi hA
    have : Nonempty (X i) := ⟨o i⟩
    refine change (hB i) hA hi fun z hz => ?_
    filter_upwards [off.filter_mono (nhds_le_nhdsSet hz)] with w hw
    dsimp only [G]
    rw [show t w = 0 from Subtype.ext hw, chord_zero]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
