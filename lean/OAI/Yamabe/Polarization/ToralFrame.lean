module

public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Manifolds.Glue.GroupExtension
import OAI.Yamabe.Polarization.ToralWinding
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
Adjust a frame on a punctured sphere so that its gauge part on the cap lies in the diagonal
torus.
-/

namespace OAI

noncomputable section

namespace Yamabe.Polarization

open Manifolds Monopole TorusCap RoundSphere Set
open scoped unitInterval

private theorem core_map_nullhomotopic {f : DiskBundle → SpinGaugeGroup} (cf : Continuous f)
    (h : HomotopicToOne (f ∘ DiskBundle.core)) : HomotopicToOne f := by
  let r (p : I × DiskBundle) : Disk :=
    ⟨(1 - (p.1 : ℝ)) • p.2.1.val, by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.2.1)).trans p.2.1.2⟩
  have cr : Continuous r := by unfold r; fun_prop
  refine (h.comp (continuous_snd (X := Disk))).of_homotopy _
    (cf.comp (cr.prodMk continuous_snd.snd)) ?_ ?_
  · rintro ⟨z, a⟩
    simp [r]
  · intro x
    simp [r, DiskBundle.core]

private theorem exists_toral_cap_representative {f : DiskBundle → SpinGaugeGroup} (sf : Smooth ⊤ f) :
    ∃ k : DiskBundle → SpinGaugeGroup, Smooth ⊤ k ∧ HomotopicToOne (fun d ↦ (f d)⁻¹ * k d) ∧
      ∀ d, ∃ s t, k d = SpinGaugeGroup.proj (s, DiagonalTorus.gauge t) := by
  obtain ⟨k, sk, h, hk⟩ := ToralWinding.toral_representative (sf.comp DiskBundle.smooth_core).continuous
  exact ⟨k ∘ Prod.snd, sk.comp smooth_snd,
    core_map_nullhomotopic (sf.continuous.inv.mul (sk.continuous.comp continuous_snd)) h, fun d ↦ hk d.2⟩

variable {E X : MeasuredManifold.{0} (Rn 4)} [Boundaryless X]

/-- Punctured frame adapted to the cap marking: the change of frame
to the marking has pointwise representatives with diagonal gauge part. -/
public theorem exists_toral_frame {g : Glue E DiskBundle X Tor3} (hg : g.Regular)
    (ht : TopologicalSphere X)
    {x : X} (hx : x ∉ range g.right) {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤)
    {v} (hv : (B.pull g.right).SmoothBundleMap 1 ⊤ v) :
    ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ ∧ ∀ d, ∃ s t, v d * f (g.right d) = SpinGaugeGroup.proj (s, DiagonalTorus.gauge t) := by
  obtain ⟨f, hf⟩ := ht.frame_compl x hB.regularOn
  let m (d) := v d * f (g.right d)
  have sm : Smooth ⊤ m := by
    have hfr := hf.pull hg.smooth_right.smoothOn
      (show MapsTo g.right univ {x}ᶜ from fun d _ e ↦ hx ⟨d, e⟩)
    exact fun d ↦ Bundle.smoothFrameAt_one.mp ((hv d).act (hfr d trivial))
  obtain ⟨k, sk, h, hk⟩ := exists_toral_cap_representative sm
  obtain ⟨u, su, eu⟩ := hg.extend_right_null (sm.ginv.gmul sk) h
  refine ⟨fun y ↦ f y * u y, hf.mul su.smoothOn, fun d ↦ ?_⟩
  have e : v d * (f (g.right d) * u (g.right d)) = k d := by
    rw [← mul_assoc, eu]
    exact mul_inv_cancel_left (m d) _
  exact e.symm ▸ hk d

end Yamabe.Polarization

end

end OAI
