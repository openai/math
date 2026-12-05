module

public import OAI.Yamabe.Monopole.DualityRepresentations

namespace OAI

/-! Equivariance of duality projections. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole.DualityComponents
open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fieldPlus_val (R : SO4) (v : Fin 2 → E4) :
    fieldPlus (SO4.val R ∘ v) = rot R (fieldPlus v) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, spin_real]
  exact fieldPlus_coverHom s v

lemma dot_rot (R : SO4) (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot (rot R x) t = dot x (rot R⁻¹ t) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, ← map_inv Spin4.rot, rot_rot, spin_real, dot_spin]
  rfl

lemma pull_ofPlus_inv (R : SO4) (x : DualityComponents E) :
    Alternating.pull (SO4.mat R⁻¹) (ofPlus x) = ofPlus (rot R x) := by
  ext v
  change ofPlus x (SO4.val R⁻¹ ∘ v) = _
  rw [ofPlus_apply, ofPlus_apply, fieldPlus_val, dot_rot]

lemma pull_ofPlus (R : SO4) (x : DualityComponents E) :
    Alternating.pull (SO4.mat R) (ofPlus x) = ofPlus (rot R⁻¹ x) := by
  rw [← pull_ofPlus_inv, inv_inv]

lemma fieldMinus_val (R : SO4) (v : Fin 2 → E4) :
    fieldMinus (SO4.val R ∘ v) = rotAnti R (fieldMinus v) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, spin_real]
  exact fieldMinus_coverHom s v

lemma dot_rotAnti (R : SO4) (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot (rotAnti R x) t = dot x (rotAnti R⁻¹ t) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, ← map_inv Spin4.rot, rotAnti_rot, spin_real, dot_spin]
  rfl

lemma pull_ofMinus_inv (R : SO4) (x : DualityComponents E) :
    Alternating.pull (SO4.mat R⁻¹) (ofMinus x) = ofMinus (rotAnti R x) := by
  ext v
  change ofMinus x (SO4.val R⁻¹ ∘ v) = _
  rw [ofMinus_apply, ofMinus_apply, fieldMinus_val, dot_rotAnti]

lemma pull_ofMinus (R : SO4) (x : DualityComponents E) :
    Alternating.pull (SO4.mat R) (ofMinus x) = ofMinus (rotAnti R⁻¹ x) := by
  rw [← pull_ofMinus_inv, inv_inv]

private lemma pull_split (R : SO4) (ω : Alternating E4 E 2) :
    Alternating.pull (SO4.mat R) ω =
    ofPlus (rot R⁻¹ (plus ω)) + ofMinus (rotAnti R⁻¹ (minus ω)) := by
  rw [← pull_ofPlus, ← pull_ofMinus]
  nth_rw 1 [← ofPlus_add_ofMinus ω]
  exact map_add (Alternating.pullL (SO4.mat R)) _ _

lemma plus_pull (R : SO4) (ω : Alternating E4 E 2) :
    plus (Alternating.pull (SO4.mat R) ω) = rot R⁻¹ (plus ω) := by
  rw [pull_split]
  simp

lemma plus_pull_inv (R : SO4) (ω : Alternating E4 E 2) :
    plus (Alternating.pull (SO4.mat R⁻¹) ω) = rot R (plus ω) := by
  rw [plus_pull, inv_inv]

lemma plus_rotMap (p : SO4 × (E ≃L[ℝ] E)) (ω : Alternating E4 E 2) :
    plus (Alternating.map (p.2 : E →L[ℝ] E) (Alternating.pull (SO4.mat p.1⁻¹) ω)) =
    rotMap p (plus ω) := by
  rw [plus_map, plus_pull_inv, rotMap_apply]

lemma ofPlus_rotMap (p : SO4 × (E ≃L[ℝ] E)) (x : DualityComponents E) :
    ofPlus (rotMap p x) =
    Alternating.map (p.2 : E →L[ℝ] E) (Alternating.pull (SO4.mat p.1⁻¹) (ofPlus x)) := by
  rw [rotMap_apply, pull_ofPlus_inv, map_ofPlus]

lemma minus_pull (R : SO4) (ω : Alternating E4 E 2) :
    minus (Alternating.pull (SO4.mat R) ω) = rotAnti R⁻¹ (minus ω) := by
  rw [pull_split]
  simp

lemma minus_pull_inv (R : SO4) (ω : Alternating E4 E 2) :
    minus (Alternating.pull (SO4.mat R⁻¹) ω) = rotAnti R (minus ω) := by
  rw [minus_pull, inv_inv]

lemma minus_rotMap (p : SO4 × (E ≃L[ℝ] E)) (ω : Alternating E4 E 2) :
    minus (Alternating.map (p.2 : E →L[ℝ] E) (Alternating.pull (SO4.mat p.1⁻¹) ω)) =
    rotMapAnti p (minus ω) := by
  rw [minus_map, minus_pull_inv, rotMapAnti_apply]

lemma ofMinus_rotMap (p : SO4 × (E ≃L[ℝ] E)) (x : DualityComponents E) :
    ofMinus (rotMapAnti p x) =
    Alternating.map (p.2 : E →L[ℝ] E) (Alternating.pull (SO4.mat p.1⁻¹) (ofMinus x)) := by
  rw [rotMapAnti_apply, pull_ofMinus_inv, map_ofMinus]

end Yamabe.Monopole.DualityComponents

end

end OAI
