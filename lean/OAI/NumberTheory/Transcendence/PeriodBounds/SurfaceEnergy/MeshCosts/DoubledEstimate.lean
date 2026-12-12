module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitGluing
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshSemicontinuity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds

/-!
# Double estimate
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
  [CuspComparison.{v}] [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
  {B : ∀ i, Form (X i)} {C : Form (UL U o)}
  {A K : ∀ i, ℂ → X i} {f : ℂ → UL U o}

lemma Tow.face_bound (hB : ∀ i, (B i).Local) (b) {g} (hg : Good g) (h : Tow A f) :
    ∃ x, Tendsto (fun i => (B i).faceJ b g (A i)) U (𝓝 x) := by
  have ne (i : κ) : Nonempty (X i) := ⟨o i⟩
  obtain ⟨L,hL⟩ := h.lip
  obtain ⟨D,hD⟩ := faceJ_bound.{v} hg L
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := 0) (b := D)).ultrafilter_le_nhds'
    (U.map (fun i => (B i).faceJ b g (A i))) (hL.mono fun i hi => (hD (hB i) hi b).1)
  exact ⟨x,hx⟩

lemma Pitch.double (h : Pitch B C) (b : Bool) {g} (hg : Good g)
    (hA : Tow A f) (hK : Tow K f) {x y}
    (hx : Tendsto (fun i => (B i).faceJ b g (A i)) U (𝓝 x))
    (hy : Tendsto (fun i => (B i).faceJ (!b) g (K i)) U (𝓝 y)) :
    2 * energy g f patch ≤ x + y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨G,hG,eq,budget⟩ := rope h.stage b hg hA hK hε
  obtain ⟨z,hz⟩ := hG.face_bound h.stage b hg
  let M := Mesh.pair b
  let D i j := cond j (K i) (G i)
  have ends : Ends D (fun _ => f) := by
    obtain ⟨L,hL⟩ := hG.lip
    obtain ⟨N,hN⟩ := hK.lip
    refine ⟨⟨max L N,?_⟩,?_⟩
    · filter_upwards [hL,hN] with i h₁ h₂
      rintro (_|_)
      · exact h₁.weaken (le_max_left _ _)
      · exact h₂.weaken (le_max_right _ _)
    · rintro (_|_)
      · exact hG.point
      · exact hK.point
  have fits (i) : M.Fits (D i) := by
    have e (j) (s) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
        D i j (M.side s t) = K i (M.side s t) := by
      cases j
      · exact eq i ⟨subset_closure (M.side_mem s ht),M.side_notMem_interior _ _⟩
      · rfl
    intro s hs t ht
    rw [e _ _ ht,e _ _ (one_sub_mem ht)]
    exact Mesh.fits_pair b (K i) hs t ht
  have lim : Tendsto (fun i => (B i).meshJ M (fun _ => g) (D i)) U (𝓝 (y+z)) := by
    simpa [M,D,Form.meshJ,tsum_fintype,Mesh.neg_pair] using hy.add hz
  have H := h.closed (Mesh.closed_pair b) (smooth_iff.mpr (fun _ => hg)) ends
    (.of_forall fits) (Mesh.fits_pair b f) lim
  have zle := le_of_tendsto_of_tendsto hz (hx.add_const ε) budget
  cases b <;> simp [Form.meshJ,tsum_fintype,Mesh.neg_pair,Form.faceJ] at H <;> linarith only [H,zle]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
