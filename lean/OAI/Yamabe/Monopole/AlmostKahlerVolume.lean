module

public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Manifolds.Riemannian.MetricVolume
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Fredholm.VolumeForm
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.Solder.Volume

namespace OAI

/-! Volume of valid geometry. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}

open Fredholm

omit [FiniteDimensional ℝ E] in
private theorem rank_of_inv {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible) :
    Module.finrank ℝ E = 4 := by
  obtain ⟨u,_⟩ := hθ
  rw [u.toLinearEquiv.finrank_eq]
  exact finrank_euclideanSpace_fin

theorem volForm_gram {θ : E →L[ℝ] E4} (hθ : θ.IsInvertible) :
    Gram.volForm (gram θ) ((LinearOrientation.cmap θ).symm (LinearOrientation.coordinateOrientation 4)) 4 =
      (2:ℝ)⁻¹ • Alternating.scalarWedge (omega θ) (omega θ) := by
  have hp : LinearOrientation.Pos ((LinearOrientation.cmap θ).symm (LinearOrientation.coordinateOrientation 4)) (LinearOrientation.coordinateOrientation 4) θ :=
    ⟨hθ.bijective, SignEquiv.apply_symm_apply ..⟩
  rw [gram, Gram.volForm_pull _ (rank_of_inv hθ) hp]
  let v := Gram.volForm (Gram.std E4) (LinearOrientation.coordinateOrientation 4) 4
  have hv : v E4.basis = 1 := Gram.volForm_rn_basis 4
  ext w
  have hw : v (θ ∘ w) = v E4.basis * E4.basis.toBasis.det (θ ∘ w) :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det E4.basis.toBasis v.toAlternatingMap) _
  change v (θ ∘ w) = _
  rw [hw, hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul, omega_sq_apply]
  ring

variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
variable {ω : Alternating E ℝ 2}

omit [RegularModel X ⊤] in
theorem Valid.volForm_eq (h : Valid o g a x) (hω : ω ∈ (a x).axis) :
    g.volumeForm o 4 x = (2:ℝ)⁻¹ • Alternating.scalarWedge ω ω := by
  obtain ⟨e,_,h⟩ := h
  rw [Riemannian.volumeForm, h.metric, h.orient]
  rw [h.represents.axis] at hω
  rcases hω with hw|hw
  · rw [hw]
    exact volForm_gram h.inv
  · rw [Set.mem_singleton_iff] at hw
    rw [hw, Alternating.scalarWedge_neg_left, Alternating.scalarWedge_neg_right, neg_neg]
    exact volForm_gram h.inv

omit [RegularModel X ⊤] in
theorem Valid.den_eq (h : Valid o g a x) (hω : ω ∈ (a x).axis) (L : (Fin 4 → ℝ) →L[ℝ] E) :
    Gram.density (g x) L = |Alternating.scalarWedge ω ω (Density.col L) / 2| := by
  have hv := h.volForm_eq hω
  obtain ⟨_,_,hp⟩ := h
  rw [← Gram.abs_volForm_col _ (o x) (rank_of_inv hp.inv)]
  change |g.volumeForm o 4 x _| = _
  rw [hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul]

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
