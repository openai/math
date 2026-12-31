module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.SolutionsProof

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Recovery
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketFirst
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Window
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! P6 ex:first. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter SatakeEq

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] {n : ℕ} {π : UCusp F n}
  {m : (Fin n → ZF K ι) → ℂ} {R : FRep ℂ (Fin n → KF K ι)}

private lemma growth (hm : FirstSolution K ι π m) (hr : R.IsContinuous) (u : R) :
    ∃ d, PacketGrowth R (packet hm.1.1 hr u) d := by
  obtain ⟨C,d,h⟩ := hm.2
  refine ⟨d, fun ℓ ↦ ⟨max C 0 * ‖coefMap hr u ℓ‖,
    mul_nonneg (le_max_right ..) (norm_nonneg _), fun t ↦ ?_⟩⟩
  rw [mul_right_comm]
  apply packet_le
  rintro z rfl
  exact (h z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

variable [PrimeDistribution K]

theorem FirstSolution.solution [NeZero n] (hm : FirstSolution K ι π m)
    {X : FRep ℂ (ZF K ι)} (hx : CenteredMatch n π.satake X) :
    Solution K ι π m := by
  obtain ⟨w,hw⟩ := hx.hasVolume
  apply (hx.detMap_iff w hw _).mp
  refine hx.mem_detMap hm.1.1 ?_ w hw
  intro R hr u
  have e := hx.frobEq le_rfl (Set.mem_singleton _) (packetEq hm.1 hr u)
  obtain ⟨d,hg⟩ := growth hm hr u
  refine ⟨e, Regular.finiteOrbit_first hr (regular_packet _ hr u) hg
    (fun k ↦ X.char (1,k)) ?_ ?_ (windows K ι e) ?_⟩
  · exact hx.continuous.continuous_char.comp (continuous_const.prodMk continuous_id)
  · change X.char 1 = _
    rw [FRep.char_one_group, hx.dim]
  · rintro z ⟨v,hv,hz⟩
    rw [hv z hz]
    simp [FRep.char, hx.compact z]

variable [HasCoeff K] [HasPicard K]

theorem MainAt.first (h : MainAt K ι π) (hc : π.Centered) [NeZero n] :
    FirstSolution K ι π m ↔ Solution K ι π m := by
  refine ⟨fun hm ↦ hm.solution (h.toMatch hc), fun hm ↦ ?_⟩
  obtain ⟨C,hC⟩ := (h.solutions hc).bounded m hm
  refine ⟨⟨hm.1, ?_⟩, C, 0, by simpa⟩
  refine hm.2.mono fun H hH ↦ (hH.filter_mono degreeOne_le_cofinite).mono ?_
  intro v hv f hf
  obtain ⟨z,hz,he⟩ := hv f hf
  refine ⟨z,hz, fun a ha ↦ he a ?_⟩
  rw [Set.mem_singleton_iff.mp ha]
  exact ⟨le_rfl, by exact_mod_cast NeZero.one_le⟩

theorem Result.first (h : Result K) : First K := by
  intro F _ _ ι n hn π hc m
  have : NeZero n := ⟨by omega⟩
  exact (h.main ι π).first hc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
