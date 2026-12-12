module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FixedTarget
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# One-face stability wrappers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology

universe u v

private def strand (b : Bool) : Mesh Unit := Mesh.loose (fun _ => b)

private lemma strand_cost {X : Type v} [MetricSpace X] (B : Form X) (b g f) :
    B.meshJ (strand b) (fun _ => g) (fun _ => f) = B.faceJ b g f := by
  simp [Form.meshJ]
  rfl

private lemma strand_smooth {g} (hg : Good g) :
    Cloth.Smooth (fun _ : Unit => g) :=
  ⟨fun _ => hg.1,fun _ => hg.2⟩

variable {κ : Type u}

lemma still_face [Still.{u,v}]
    {X : Type v} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid) (b : Bool) {g} (hg : Good g)
    {l : Filter κ} {A : κ → ℂ → X} {L} (hL : ∀ᶠ k in l, LipschitzOnWith L (A k) patch)
    {f : ℂ → X} (hf : ∀ z ∈ patch, Tendsto (fun k => A k z) l (𝓝 (f z)))
    {r : ℝ} (hr : r < B.faceJ b g f) :
    ∀ᶠ k in l, r < B.faceJ b g (A k) := by
  simp_rw [← strand_cost] at hr ⊢
  exact Still.lsc hB _ (strand_smooth hg) (L := L) (hL.mono fun _ h _ => h) (fun _ => hf) hr

variable {X : κ → Type v} [∀ i, MetricSpace (X i)]
    {U : Ultrafilter κ} {o : ∀ i, X i}
    {A : ∀ i, ℂ → X i} {f : ℂ → UL U o}
    {B : ∀ i, Form (X i)} {D : Form (UL U o)}

lemma Tow.ends (hf : Tow A f) (ι : Type) :
    Ends (fun i (_ : ι) => A i) (fun _ => f) where
  lip := by
    obtain ⟨L,h⟩ := hf.lip
    exact ⟨L,h.mono fun _ h _ => h⟩
  point _ := hf.point

lemma WeakStability.total (h : WeakStability B D) (hf : Tow A f)
    {g} (hg : Good g)
    (he : Tendsto (fun i => energy g (A i) patch) U (𝓝 (energy g f patch))) :
    Tendsto (fun i => (B i).total (A i) patch) U (𝓝 (D.total f patch)) := by
  simpa [signed,strand,Mesh.loose, Mesh.sign] using
    h (strand false) (strand_smooth hg) (hf.ends Unit) (by simpa)

lemma LimitBounds.face (h : LimitBounds B D) (hf : Tow A f) (b : Bool)
    {g} (hg : Good g) :
    ∃ r, D.faceJ b g f ≤ r ∧ Tendsto (fun i => (B i).faceJ b g (A i)) U (𝓝 r) := by
  simpa only [strand_cost] using h.lsc (strand b) (strand_smooth hg) (hf.ends Unit)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
