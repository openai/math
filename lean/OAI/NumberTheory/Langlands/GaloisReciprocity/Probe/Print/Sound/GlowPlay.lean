module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Glow
public import OAI.NumberTheory.Langlands.Roll.Play.PlayVector
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.HueCorrelation

/-!
# Spectral energy of a glow
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open LinearAlgebra.Langlands.MatrixTape ProbeData
open scoped RealInnerProductSpace _root_.Matrix

namespace Sound

open Analysis.Langlands Probability.Langlands

variable (h : X.Sound P w m)
include h

private lemma prism_mul (a k : galMask K S) (i) :
    X.prism (X.C.base.proj ↑(k*a))⁻¹ i * (X.prism (X.C.base.proj a)⁻¹ i)ᴴ =
      (X.τ i).T (X.C.base.proj k) := by
  rw [prism, prism, inv_inv, inv_inv, ← (h.tint i).T_inv,
    ← (h.tint i).T_mul ((h.paint_proj _).mpr (k*a).prop)]
  change (X.τ i).T (X.C.base.proj (k * (a : K)) * _) = _
  rw [map_mul, mul_inv_cancel_right]

omit h in
private lemma factor (u v t : ℝ) :
    u / Real.sqrt 2 * (v / Real.sqrt 2 * (2 * t)) = u * v * t := by
  rw [← mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
  ring

private lemma overlap (a k : galMask K S) :
    ⟪X.glow m (X.C.base.proj (a : K)⁻¹),
      X.glow m (X.C.base.proj ((k*a : galMask K S) : K)⁻¹)⟫ =
      m.b (galMask.gal K S a) * m.b (galMask.gal K S (k*a)) *

        (d.collision (galMask.gal K S a) (galMask.gal K S (k*a))
          (fun i => d.block P i k)).re := by
  rw [map_inv, map_inv, glow, glow, real_inner_smul_left, real_inner_smul_right,
    inner_polar, column, column, signed_hue, factor]
  obtain ⟨hx,hy,hb⟩ := h.desc (h.color_proj a)
  obtain ⟨hx',hy',hb'⟩ := h.desc (h.color_proj (k*a))
  simp only [h.prism_mul, h.char, collision, hx, hx', hy, hy', hb, hb', ProbeData.block]

lemma play [MeasurableSpace K] [BorelSpace K] (hd : d.Basic) (hm : m.Basic)
    (hc : d.Centered P m) {s : Roll K} {E : Param K → EulerData ℚ} (hs : s.Play E)
    {α : Type} [Fintype α] (b : OrthonormalBasis α ℝ (Herm (Shape d.size))) :
    ∃ f : α → Age X.C.base.G,
      (∀ i z, f i z = ⟪b i, X.lit m z⟫) ∧
      (∀ i, Age.H (f i) = 0) ∧ (∀ i, Age.V (f i) = 0) ∧
      Spectrum E (d.theta P m) m.corr (∑ i, (X.C.baseScore s).Q (f i)) := by
  refine hs.vector hm.toBasic h.tuned_glow ?_ hc b
  exact hd.overlap_H hm P (fun k => X.glow m (X.C.base.proj k))
    (fun x hx => h.glow_off (mt (h.paint_proj _).mp hx)) h.overlap

end Sound
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
