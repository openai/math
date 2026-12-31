module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Degree

/-!
# Colorability along a mass slice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

namespace Ground

open Filter _root_.Topology

variable (G : Ground)

def pitch (j : G.J) : ℤ := ∑ᶠ e, Residual.degree (J.gauge j e)

lemma pitch_mul (j k : G.J) : G.pitch (j*k) = G.pitch j + G.pitch k := by
  simp [pitch, Residual.degree_mul,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

lemma pitch_one : G.pitch 1 = 0 := by
  simpa using G.pitch_mul 1 1

lemma pitch_inv (j : G.J) : G.pitch j⁻¹ = - G.pitch j := by
  rw [eq_neg_iff_add_eq_zero, ← G.pitch_mul, inv_mul_cancel, G.pitch_one]

lemma pitch_unit (j : G.J) (h : j ∈ J.unit ..) : G.pitch j = 0 := by
  obtain ⟨x,hx⟩ := h
  rw [pitch,← hx]
  exact finsum_eq_zero_of_forall_eq_zero (fun _ => Residual.degree_of _)

lemma continuous_pitch [G.Valid] : Continuous G.pitch := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht : Tendsto (fun y => y*x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 x)).mul (tendsto_const_nhds (x := x⁻¹))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (J.Valid.co.mem_nhds)] with y hy
  exact (by have := G.pitch_unit _ hy; rw [G.pitch_mul,G.pitch_inv] at this; omega :
    G.pitch x = G.pitch y)

lemma pitch_compact [G.Valid] {K : Subgroup G.J}
    (hK : IsCompact (K : Set G.J)) {j} (h : j ∈ K) :
    G.pitch j = 0 := by
  obtain ⟨x,hx,ht⟩ := hK.exists_isMaxOn ⟨_,h⟩ G.continuous_pitch.continuousOn
  have h₁ : G.pitch (j*x) ≤ G.pitch x := ht (K.mul_mem h hx)
  have h₂ : G.pitch (j⁻¹*x) ≤ G.pitch x := ht (K.mul_mem (K.inv_mem h) hx)
  rw [G.pitch_mul] at h₁ h₂
  rw [G.pitch_inv] at h₂
  omega

end Ground

lemma Roster.pitch_compact_coord (R : Roster) [R.Valid] {K : Subgroup R.JAll}
    (hK : IsCompact (K : Set R.JAll)) {j} (h : j ∈ K) (i : R.I) :
    R.pitch (j i) = 0 :=
  R.pitch_compact (K := K.map (Pi.evalMonoidHom _ i)) (hK.image (continuous_apply i)) ⟨_,h,rfl⟩

def Setting.Portrait {R : Roster} (D : Setting R) : Prop :=
  ∀ (K : Subgroup R.JAll), IsCO K → ∀ O : Set R.JAll, IsCompact O →
    (∀ j ∈ O, ∀ i, R.pitch (j i)=0) → D.plaques.Colorable K (O \ K)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
