module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Lumina
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.ScannerMove
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! Lumina from Studio validity. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Lab Filter

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
    [Serre.Available.{0}]

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

omit [Serre.Available] in
theorem Flood.mem {σ : Type} [Fintype σ] {s : Stencil σ F}
    (f : Flood s) {z} (hz : z ∈ (orthant σ).tube) : s.route z ∈ F.cone.tube := by
  rw [mem_tube, Stencil.im_route, ← Euler.map_axis_expansion]
  intro c
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, rx_axis, Stencil.mat_axis, qr_apply]
  obtain ⟨j,hj⟩ := f.2 c
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hz i).le (Rat.cast_nonneg.mpr (f.1 i c)))
    ⟨j,Finset.mem_univ _,mul_pos (hz j) (Rat.cast_pos.mpr hj)⟩



variable [CanvasLaw] [ScannerLaw] {b : ℕ} (v : (bill x U F m).studio.Valid F.cone b)
    {r : ℝ} {D : Gleaner x U m} (d : D.Good r)

include v d

omit [ScannerLaw] in
private theorem draw : Nonempty (Draw x U F m D) := by
  obtain ⟨i⟩ := (v.look .direct d).gen
  exact ⟨(v.toCorrect.shadow d).some.ofIso (Graph.Rep.isoPost i _)⟩

variable {σ : Type} [Fintype σ] {e : σ → ℕ} {s : Stencil σ F}

private theorem scan (p : (test x U F m).Pencil e s) (h : Flood s) : (sweep p D).Good := by
  have k : (Scanner.scan D.metal ((bill x U F m).studio.lamp F.cone .direct D p)).Good := by
    apply ScannerLaw.good d.metal
    intro z hz
    have hz' := h.mem hz
    exact ⟨_,r,(v.ready.complete .direct hz').direct trivial,
      (v.shines .direct d p hz hz').shows d.metal⟩
  refine k.move _ _ _ tendsto_id (Eventually.of_forall fun i => ?_)
  let a := (look x U F m D).hComp (p.light D.metal)
  let u := Functor.isoWhiskerRight (p.light_iso D.metal)
    ((CategoryTheory.evaluation _ _).obj (Probe.bundle e i))
  exact ⟨((Functor.isoWhiskerRight a (Probe.eval ℚ e D.metal.C i)) ≪≫
    Functor.isoWhiskerLeft (look x U F m D).h u)⟩

theorem glows_of_valid : Lit x U F m D := by
  refine ⟨draw v d, fun p h => scan v d p h, ?_⟩
  intro σ _ g _ p h
  exact (scan v d p h).move _ _ _ tendsto_map (Eventually.of_forall fun _ => ⟨Iso.refl _⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
