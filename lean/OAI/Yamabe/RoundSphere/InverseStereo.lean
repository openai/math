module

public import OAI.Yamabe.RoundSphere.Stereographic
public import OAI.Yamabe.RoundSphere.InverseChart
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.RoundSphere

open Manifolds

namespace InverseChart

theorem smooth_fromCoordinates (p : S4) : Smooth ⊤ (fromCoordinates p) :=
  smooth_subtype_iff.mpr (Smooth.of_contDiff (fromCoordinates_smooth p))

theorem sa_coordinates (p : S4) {x : S4} (hx : x ≠ -p) : SmoothAt ⊤ (coordinates p) x := by
  obtain ⟨f, hf, h⟩ := coordinates_smooth_extension p
  obtain ⟨s, hs, hfs⟩ := h x hx
  rw [← show f ∘ Subtype.val = _ from funext hf]
  exact (SmoothAt.of_contDiffOn hfs hs).comp (smooth_subtype_val x)

def stereo (p : S4) : StereographicCharts S4 where
  pole := -p
  f := fromCoordinates p
  inv := coordinates p
  left := coordinates_fromCoordinates p
  right := fromCoordinates_coordinates p
  ne := fromCoordinates_ne p
  smooth := smooth_fromCoordinates p
  smooth_inv := sa_coordinates p
  isOpen := isClosed_singleton.isOpen_compl

end InverseChart

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Space X] [Space Y]

def StereographicCharts.pre (s : StereographicCharts Y) (R : E4 ≃L[ℝ] E4) :
    StereographicCharts Y where
  pole := s.pole
  f := s.f ∘ R
  inv := R.symm ∘ s.inv
  left x := by simp [s.left]
  right hx := by simp [s.right hx]
  ne x := s.ne (R x)
  smooth := s.smooth.comp (Smooth.of_contDiff R.contDiff)
  smooth_inv hx := (SmoothAt.of_contDiff R.symm.contDiff).comp (s.smooth_inv hx)
  isOpen := s.isOpen

def StereographicCharts.pull (s : StereographicCharts Y) (e : X ≃ₜ Y)
    (he : Smooth ⊤ e) (he' : Smooth ⊤ e.symm) : StereographicCharts X where
  pole := e.symm s.pole
  f := e.symm ∘ s.f
  inv := s.inv ∘ e
  left x := by simp [s.left]
  right {x} hx := by
    have : e x ≠ s.pole := fun h => hx (by rw [← h, e.symm_apply_apply])
    simp [s.right this]
  ne x := fun h => s.ne x (e.symm.injective h)
  smooth := he'.comp s.smooth
  smooth_inv {x} hx := by
    have : e x ≠ s.pole := fun h => hx (by rw [← h, e.symm_apply_apply])
    exact (s.smooth_inv this).comp (he x)
  isOpen := by
    rw [← Set.image_singleton, ← Homeomorph.preimage_symm, ← Set.preimage_compl]
    exact s.isOpen.preimage e.continuous

end Yamabe.RoundSphere

end

end OAI
