module
public import OAI.Yamabe.Clutching.HopfClassification
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

noncomputable section

namespace Yamabe.Clutching.Hopf
open Quaternion Filter ContinuousMap Set Topology
open scoped Quaternion unitInterval

private abbrev T := UnitAddCircle
private def z (x : T) : ℂ := AddCircle.homeomorphCircle one_ne_zero x

private theorem nz (x : T) : ‖z x‖ = 1 := by simp [z]

private theorem iz : Function.Injective z :=
  fun _ _ h => (AddCircle.homeomorphCircle (T := 1) one_ne_zero).injective (Subtype.ext h)

private theorem cz : Continuous z :=
  (show Continuous (fun x : Circle => (x : ℂ)) from continuous_subtype_val).comp (AddCircle.homeomorphCircle one_ne_zero).continuous

public theorem torus_null (f : C(UnitAddCircle × UnitAddCircle, S)) : f.Homotopic 1 := by
  let r (x : T) := 2 + (z x).re
  have hr (x) : 0 < r x := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (z x))).1
    rw [nz] at h
    unfold r
    linarith
  let i (p : T × T) := (r p.2 • z p.1, (z p.2).im)
  have ci : Continuous i :=
    ((continuous_const.add (Complex.continuous_re.comp (cz.comp continuous_snd))).smul
      (cz.comp continuous_fst)).prodMk (Complex.continuous_im.comp (cz.comp continuous_snd))
  refine null_lowdim (ci.isClosedEmbedding ?_) (by simp [Complex.finrank_real_complex]) f
  intro p q h
  change (_, _) = ((_, _) : ℂ × ℝ) at h
  obtain ⟨h, him⟩ := Prod.mk.inj h
  have heq := congrArg norm h
  simp only [norm_smul, nz, mul_one, Real.norm_of_nonneg (hr _).le] at heq
  rw [heq] at h
  exact Prod.ext (iz (smul_right_injective _ (hr _).ne' h))
    (iz (Complex.ext (add_left_cancel heq) him))

public theorem simply : SimplyConnectedSpace S := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨path_S, ?_⟩
  intro x γ
  let f : C(T, S) := ⟨AddCircle.liftIco 1 0 γ.extend, AddCircle.liftIco_zero_continuous
    (by simp) γ.continuous_extend.continuousOn⟩
  let a (t : I) : T := t.1
  have ca : Continuous a := (AddCircle.continuous_mk' _).comp continuous_subtype_val
  have a0 : a 0 = 0 := by simp [a]
  have a1 : a 1 = 0 := by simp [a]
  have hh (t : I) (ht : t.1 < 1) : f (a t) = γ t :=
    (AddCircle.liftIco_zero_coe_apply ⟨t.2.1,ht⟩).trans (γ.extend_apply t.2)
  have h0 : f 0 = x := by simpa [a0] using (hh 0 zero_lt_one).trans γ.source
  have hf (t : I) : f (a t) = γ t := by
    rcases t.2.2.eq_or_lt with e|e
    · rw [show t = 1 from Subtype.ext e, a1, h0, γ.target]
    · exact hh _ e
  obtain ⟨H⟩ := null_lowdim (cz.isClosedEmbedding iz) (by simp [Complex.finrank_real_complex]) f
  let G (p : I × I) := x * ((H (p.1, 0))⁻¹ * H (p.1, a p.2))
  have c : Continuous G := by unfold G; fun_prop
  refine ⟨⟨⟨⟨G, c⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · change G (0, t) = γ t
    simp [G, hf, h0]
  · change G (1, t) = x
    simp [G]
  · intro s t ht
    change G (s, t) = γ t
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl|rfl <;> simp [G, a0, a1]

public theorem locally : LocallyPathConnectedSpace S := by
  let U : Set ℍ := {x | x ≠ 0}
  let i (x : S) : U := ⟨x, nz_S x⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let r (x : U) : S := ⟨‖(x : ℍ)‖⁻¹ • (x : ℍ), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)⟩
  have c := show Continuous (fun x : U => (x : ℍ)) from continuous_subtype_val
  have cr : Continuous r :=
    ((c.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.2)).smul c).subtype_mk _
  have h : r ∘ i = id := by
    funext x
    exact Subtype.ext (show ‖(x : ℍ)‖⁻¹ • (x : ℍ) = x by rw [norm_S, inv_one, one_smul])
  have hopen : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have := hopen.locallyPathConnectedSpace
  exact (IsQuotientMap.of_comp ci cr (by rw [h]; exact .id)).locallyPathConnectedSpace

end Yamabe.Clutching.Hopf

end

end OAI
