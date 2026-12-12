module

public import OAI.Yamabe.Polarization.Reference
import OAI.Yamabe.Monopole.AdjointOrbitContraction
import OAI.Yamabe.Monopole.SpinorOrbitContraction

/-!
The lifted gauge orbit of the reference polarization contracts through symbol-compatible
complex structures.
-/

namespace OAI

namespace Yamabe.Polarization

open Manifolds Monopole Index.GaugeSign
open scoped Yamabe.NormedInstances

private theorem conjugate_mul_unit {A : Type*} [Monoid A] (u : Aˣ) (j : A) :
    u * j * ↑u⁻¹ * u = u * j := by simp

/-- Smoothly deform the lifted orbit map to the constant `reference` map. -/
public theorem reference_orbit_nullhomotopic :
    ∃ H : ℝ × (Spin4 × CoveringGaugeGroup) → SymbolAction, Smooth ⊤ H ∧ (∀ p, IsFiberPolarization (H p)) ∧
      (∀ k, H (0, k) = changeFrame (SpinGaugeGroup.proj (k.1, GaugeGroup.proj k.2)) reference) ∧
      (∀ k, H (1, k) = reference) := by
  obtain ⟨F, sf, gf, f0, f1⟩ := GaugeAlgebra.Polar.adjoint_preserves_class.homotopic
  obtain ⟨G, sg, gg, g0, g1⟩ := Spinor.Polar.spinor_preserves_class.homotopic
  refine ⟨_, (sf.prodMk sg).comp (smooth_fst.prodMk smooth_snd.snd), ?_, ?_,
    fun k => Prod.ext (f1 _) (g1 _)⟩
  · exact fun p => ⟨Prod.ext (gf _).1 (gg _).1, fun q => (gg _).2 _ ⟨q, rfl⟩⟩
  · intro k
    change (F (0, k.2), G (0, k.2)) = _
    rw [f0, g0]
    symm
    exact changeFrame_proj_reference
      (DFunLike.congr_fun (conjugate_mul_unit (GaugeAlgebra.Polar.adjointAction k.2) GaugeAlgebra.referenceStructure))
      (DFunLike.congr_fun (conjugate_mul_unit (Spinor.Polar.rep k.2) Spinor.referenceStructure))

end Yamabe.Polarization

end OAI
