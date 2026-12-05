module
public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Module.Connected

namespace OAI

noncomputable section

namespace Yamabe.Clutching.Hopf

open Quaternion ContinuousMap
open scoped Quaternion unitInterval

public abbrev S : Type := Metric.sphere (0 : ℍ) 1

public section

variable {X : Type*} [TopologicalSpace X]

theorem path_S : PathConnectedSpace S :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by rw [rank_eq_four]; norm_num) _ zero_le_one)

theorem norm_S (x : S) : ‖(x : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

theorem nz_S (x : S) : (x : ℍ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_S]; exact one_ne_zero)

theorem homotopic_mul {f₀ f₁ g₀ g₁ : C(X, S)} (hf : f₀.Homotopic f₁) (hg : g₀.Homotopic g₁) :
    (f₀ * g₀).Homotopic (f₁ * g₁) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨⟨⟨fun p => F p * G p, F.continuous.mul G.continuous⟩,
    fun x => congrArg₂ (· * ·) (F.map_zero_left x) (G.map_zero_left x),
    fun x => congrArg₂ (· * ·) (F.map_one_left x) (G.map_one_left x)⟩⟩

@[expose] def RadiallyHomotopic (f : X → ℍ) (g : C(X, S)) : Prop :=
  ∃ h : C(X, S), (∀ x, (h x : ℍ) = ‖f x‖⁻¹ • f x) ∧ h.Homotopic g

namespace RadiallyHomotopic

variable {f : X → ℍ} {g : C(X, S)}

theorem refl (g : C(X, S)) : RadiallyHomotopic (fun x => g x) g :=
  ⟨g, fun x => by rw [norm_S, inv_one, one_smul], Homotopic.refl _⟩

theorem out {h : C(X, S)} (hh : RadiallyHomotopic (fun x => h x) g) : h.Homotopic g := by
  obtain ⟨h', e, hh⟩ := hh
  have : h' = h := ContinuousMap.ext fun x => Subtype.ext (by rw [e, norm_S, inv_one, one_smul])
  rwa [← this]

theorem mul {f' : X → ℍ} {g' : C(X, S)} (h : RadiallyHomotopic f g) (h' : RadiallyHomotopic f' g') :
    RadiallyHomotopic (fun x => f x * f' x) (g * g') := by
  obtain ⟨a, ea, ha⟩ := h
  obtain ⟨b, eb, hb⟩ := h'
  refine ⟨a * b, fun x => ?_, homotopic_mul ha hb⟩
  change (a x : ℍ) * (b x : ℍ) = _
  rw [ea, eb, smul_mul_assoc, mul_smul_comm, norm_mul, mul_inv, mul_smul]

private theorem normalized_mem {q : ℍ} (hq : q ≠ 0) :
    ‖q‖⁻¹ • q ∈ Metric.sphere (0 : ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)

theorem const {q : ℍ} (hq : q ≠ 0) : RadiallyHomotopic (fun _ : X => q) 1 := by
  let x : S := ⟨_, normalized_mem hq⟩
  let := path_S
  let p := PathConnectedSpace.somePath x 1
  exact ⟨ContinuousMap.const X x, fun _ => rfl,
    ⟨⟨⟨fun z => p z.1, p.continuous.comp continuous_fst⟩, fun _ => p.source, fun _ => p.target⟩⟩⟩

theorem deform {a : X → ℍ} (ha : RadiallyHomotopic a g) (F : I × X → ℍ) (c : Continuous F)
    (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = a x)
    (nz : ∀ p, F p ≠ 0) : RadiallyHomotopic f g := by
  obtain ⟨b, eb, hb⟩ := ha
  let H : C(I × X, S) :=
    ⟨fun p => ⟨_, normalized_mem (nz p)⟩, Continuous.subtype_mk
      ((c.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz p))).smul c) _⟩
  have ee (p) : (H p : ℍ) = ‖F p‖⁻¹ • F p := rfl
  let b₀ : C(X, S) :=
    ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨b₀, fun x => ?_, Homotopic.trans ⟨⟨H, fun _ => rfl, fun x => ?_⟩⟩ hb⟩
  · change (H (0, x) : ℍ) = _
    rw [ee, h0]
  · change H (1, x) = b x
    exact Subtype.ext (by rw [ee, eb, h1])

theorem close {x : S} {q : ℍ} (hd : dist q x < 1) : q ≠ 0 := by
  rintro rfl
  rw [dist_zero_left, norm_S] at hd
  exact lt_irrefl _ hd

theorem of_close (hf : RadiallyHomotopic f g) (c : Continuous f) (h : C(X, S))
    (hd : ∀ x, dist (f x) (h x : ℍ) < 1) : h.Homotopic g := by
  apply out
  let a : X → ℍ := fun x => h x
  have ca : Continuous a := continuous_subtype_val.comp h.continuous
  refine hf.deform (fun p => a p.2 + (p.1 : ℝ) • (f p.2 - a p.2)) ?_ ?_ ?_ ?_
  · exact (ca.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((c.sub ca).comp continuous_snd))
  · intro x
    change a x + (0 : ℝ) • _ = a x
    simp
  · intro x
    change a x + (1 : ℝ) • (f x - a x) = _
    rw [one_smul, add_sub_cancel]
  · rintro ⟨t, x⟩
    apply close (x := h x)
    change dist (a x + (t : ℝ) • (f x - a x)) (a x) < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg t.2.2) (hd x)

end RadiallyHomotopic
end

end Yamabe.Clutching.Hopf

end

end OAI
