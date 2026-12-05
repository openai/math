module

public import OAI.Yamabe.TorusCap.LowModeAnalysis.FiberDiagonalization
public import OAI.Yamabe.TorusCap.FullTrace.Identities
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry

namespace OAI

/-!
# Moving the soft projection

Against a dual mode at the initial reference, the positive projection at
the new reference reads exactly those soft coefficients with positive shift.
Any resonance of the new reference (sufficiently nearby) is also an original
resonance with unchanged weight evaluation; its dual mode works at both
references, and the coefficients agree.
-/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis.ModeTest
open Yamabe Monopole Manifolds TangentialTrace Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace

/-- Reading the coefficient on soft modes of `r`. -/
def coeff (i : ModeTest) (r : TorusAngles) : TangentialTrace →L[ℝ] ℂ :=
  i.coord ∘L eval 0 ∘L projection r .low

theorem coeff_eq (i : ModeTest) (r : TorusAngles) (u : TangentialTrace) :
    i.coeff r u = i.coord (projection r .low u 0) := by simp [coeff]

variable {r t : TorusAngles} {i : ModeTest}

theorem coeff_zero (hi : ¬ i.Resonant r) (u : TangentialTrace) : i.coeff r u = 0 := by
  rw [coeff_eq]; exact coord_zero hi (parallel_projection_lowMode r u)

theorem coeff_proj_lowMode (i : ModeTest) (r : TorusAngles) (u : TangentialTrace) :
    i.coeff r (projection r .low u) = i.coeff r u := by simp [coeff_eq]

private theorem by_dual {m : TangentialTrace} (hm : Parallel r m) {k : ℂ}
    (hd : ∀ v, ⟪v, m 0⟫ = ⟪i.coord v, k⟫) (u : TangentialTrace) :
    ⟪i.coeff r u, k⟫ = ∫ y, ⟪u y, m y⟫ := by
  have h (y) : ⟪projection r .low u y, m y⟫ = ⟪i.coeff r u, k⟫ := by
    obtain ⟨_,hg⟩ := parallel_transport_exists r y
    rw [hg _ (parallel_projection_lowMode r u), hg m hm, TangentialFiber.inner_uniformAct, hd, coeff_eq]
  have hh := l2inner_projection r .low u m
  rw [(projection_lowMode_eq_self_iff r m).mpr hm] at hh
  simp_rw [h] at hh
  simpa [Measure.real, volume_pi, Measure.pi_univ, AddCircle.measure_univ] using hh

theorem coeff_pos (i : ModeTest) (r t : TorusAngles) (u : TangentialTrace) :
    i.coeff r (projection t .positive u) = if 0 < i.shift (t-r) then i.coeff r u else 0 := by
  by_cases hi : i.Resonant r
  swap
  · simp [coeff_zero hi]
  apply ext_inner_right ℝ
  intro k
  obtain ⟨m,hm,hd,he⟩ := dual_mode hi k
  have hsgn : 0 < 4 * π * i.shift (t-r) ↔ 0 < i.shift (t-r) :=
    mul_pos_iff_of_pos_left (by positivity)
  rw [by_dual hm hd, l2inner_projection, projection_pos_eigen (he t)]
  simp only [hsgn]
  split
  · exact (by_dual hm hd u).symm
  · simp

structure Close (r t : TorusAngles) : Prop where
  near : Nearby r t
  sub : ∀ {u}, projection t .low u = u → projection r .low u = u

theorem eventually_close (r : TorusAngles) : ∀ᶠ t in 𝓝 r, Close r t := by
  filter_upwards [eventually_nearby r, eventually_projection_lowMode r] with t ht h
  refine ⟨ht, fun {u} hu => ?_⟩
  rw [← hu, ← projection_comm_lowMode, h]

theorem coeff_move_lowMode (h : Close r t) (i : ModeTest) {u : TangentialTrace}
    (hu : projection t .low u = u) :
    i.coeff r u = i.coeff t u := by
  rw [coeff_eq, coeff_eq, h.sub hu, hu]

theorem coeff_move (h : Close r t) (i : ModeTest) (u : TangentialTrace) :
    i.coeff t u = if i.weight (t-r) = 0 then i.coeff r u else 0 := by
  by_cases hi : i.Resonant t
  · rw [ite_eq_left ((h.near i).mp hi).2]
    apply ext_inner_right ℝ
    intro k
    obtain ⟨m,hm,hd,-⟩ := dual_mode hi k
    have hm' := (projection_lowMode_eq_self_iff r m).mp
      (h.sub ((projection_lowMode_eq_self_iff t m).mpr hm))
    rw [by_dual hm hd, by_dual hm' hd]
  · rw [coeff_zero hi]
    split
    next hz =>
      exact (coeff_zero (fun hr => hi ((h.near i).mpr ⟨hr,hz⟩)) u).symm
    · rfl

end Yamabe.TorusCap.LowModeAnalysis.ModeTest

end

end OAI
