module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-saving truncation by marking height

A compact set in the finite adèles suffices even to cover all labels if
we allow the archimedean height bound to grow through a compact exhaustion.
Indeed labels with some height at the tail-setting finite level come
arbitrarily close to every label, so a bounded move suffices.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Set Filter _root_.MeasureTheory MGL _root_.Topology
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

lemma center (g : MGL S.n (Adele F)) : toAuto (centered g) = toAuto g :=
  toAuto_split_mul _ _

public lemma roof_move {K} (hK : IsCompact K)
    {D : Set (MGL S.n (Adele F))} (hD : IsCompact D) :
    ∃ K', IsCompact K' ∧ ∃ C ≥ (1 : ℝ), ∀ H x, x ∈ S.roof K H →
      ∀ g ∈ D, g • x ∈ S.roof K' (C * H) := by
  have h := hD.inv.image continuous_centered
  obtain ⟨C,hC⟩ := (h.image continuous_height).bddAbove
  refine ⟨_, hK.mul (h.image continuous_finite), max 1 C, le_max_left _ _, ?_⟩
  rintro H x ⟨f,rfl,hf,hk,hle⟩ g hg
  refine ⟨centered (f*g⁻¹), by rw [S.center,toAuto_mul,inv_inv],detNorm_centered _, ?_, ?_⟩
  · rw [map_mul,centered_of_detNorm hf,map_mul]
    exact mul_mem_mul hk ⟨_,⟨_,inv_mem_inv.mpr hg,rfl⟩,rfl⟩
  · rw [map_mul,centered_of_detNorm hf,mul_comm (max _ _)]
    exact (height_mul_le _ _).trans (mul_le_mul hle
      ((hC ⟨_,⟨_,inv_mem_inv.mpr hg,rfl⟩,rfl⟩).trans (le_max_right _ _))
      (height_pos _).le ((height_pos _).le.trans hle))

local notation "markM" => markMeasure S.n F
local notation "G" => MGL S.n (Adele F)

def TailRoof : Prop :=
  ∃ K, IsCompact K ∧ ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ H, 1 ≤ H →
    (markM).real (S.roof K H)ᶜ ≤ C * H ^ (-δ)

lemma dense_exhaust (tail : S.TailRoof) [IsProbabilityMeasure markM] :
    ∃ K, IsCompact K ∧ ∀ C, IsCompact C → ∃ H ≥ 1, C ⊆ S.roof K H := by
  obtain ⟨K,hK,δ,hd,B,_,small⟩ := tail
  obtain ⟨W,hW,h1⟩ := exists_compact_mem_nhds (1 : G)
  let U := interior W
  have hU : IsOpen U := isOpen_interior
  obtain ⟨K',hK',A,ha,claim⟩ := S.roof_move hK hW
  have op (x : AutoSpace S.n F) : IsOpenMap (fun g : G => g • x) := by
    obtain ⟨g,rfl⟩ := toAuto_surjective x
    convert isOpenQuotientMap_toAuto.isOpenMap.comp
      ((Homeomorph.mulLeft g).isOpenMap.comp (isOpenMap_inv _)) using 1
    ext h
    simp [Function.comp_def,toAuto_mul]
  refine ⟨K',hK',fun C hC => ?_⟩
  refine hC.induction_on (p := fun s => ∃ H ≥ 1, s ⊆ S.roof K' H)
    ⟨1,le_rfl,empty_subset _⟩
    (fun _ _ h ih => ih.imp fun _ p => ⟨p.1,h.trans p.2⟩) ?_ ?_
  · intro s t ih jh
    obtain ⟨H,n,i⟩ := ih; obtain ⟨H',_,j⟩ := jh
    exact ⟨max H H',le_max_of_le_left n,union_subset
      (i.trans (S.roof_mono Subset.rfl (le_max_left _ _)))
      (j.trans (S.roof_mono Subset.rfl (le_max_right _ _)))⟩
  · intro x hx
    let V := (fun g : G => g • x) '' U⁻¹
    have ne : V.Nonempty :=
      ⟨_,1,by simpa [Set.mem_inv] using mem_interior_iff_mem_nhds.mpr h1,rfl⟩
    have nz : (spaceMeasure S.n F univ)⁻¹ ≠ 0 := by
      intro hn
      have e := measure_univ (μ := markM)
      simp [markMeasure,hn] at e
    have pos : 0 < (markM).real V := ENNReal.toReal_pos (by
      simp only [markMeasure,Measure.smul_apply,smul_eq_mul]
      exact mul_ne_zero nz ((op x _ hU.inv).measure_pos _ ne).ne') (measure_ne_top _ _)
    have lim := (tendsto_rpow_neg_atTop hd).const_mul B
    rw [mul_zero] at lim
    obtain ⟨H,n,h⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (lim.eventually (gt_mem_nhds pos))).exists
    obtain ⟨y,⟨g,hg,rfl⟩,hy⟩ := not_subset.mp (show ¬ V ⊆ (S.roof K H)ᶜ from
      fun sub => (not_lt_of_ge (measureReal_mono sub))
        ((small H n).trans_lt h))
    refine ⟨_,nhdsWithin_le_nhds ((op (g • x) _ hU).mem_nhds
      ⟨g⁻¹,hg,inv_smul_smul g x⟩),A*H,one_le_mul_of_one_le_of_one_le ha n,?_⟩
    rintro _ ⟨_,hk,rfl⟩
    exact claim H _ (not_not.mp hy) _ (interior_subset hk)


local notation "volX" => spaceMeasure S.n F

lemma vol_ne : volX univ ≠ 0 :=
  (isOpen_univ.measure_pos _ univ_nonempty).ne'

lemma prob [HasFiniteVolume] : IsProbabilityMeasure markM :=
  ⟨by rw [markMeasure,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel (vol_ne S) (measure_ne_top _ _)]⟩

lemma tailRoof [ReductionTheory] : S.TailRoof := by
  obtain ⟨K,hK,δ,hd,C,hC,tail⟩ := ReductionTheory.tail S.n F
  refine ⟨K,hK,δ,hd,(volX univ).toReal⁻¹ * C,
    mul_pos (inv_pos.mpr (ENNReal.toReal_pos (vol_ne S) (measure_ne_top _ _))) hC,?_⟩
  intro H hH
  have pos : 0 < H := one_pos.trans_le hH
  rw [Measure.real,markMeasure,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_assoc]
  gcongr
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (tail H hH)).trans
    (ENNReal.toReal_ofReal (by positivity)).le

public lemma exhaust [HaveTrajectory] [HasFiniteVolume] :
    ∃ K, IsCompact K ∧ ∀ C, IsCompact C → ∃ H ≥ 1, C ⊆ S.roof K H := by
  let := prob S
  exact S.dense_exhaust S.roofs.tail

public lemma Scope.exhaust {S : FieldSetup F} {p} (l : S.Scope p) [HaveTrajectory] [HaveLocale] :
    ∃ K, IsCompact K ∧ ∀ C, IsCompact C → ∃ H ≥ 1, C ⊆ S.roof K H := by
  let := l.action
  let : IsProbabilityMeasure (markMeasure S.n F) := l.geometry_OK.prob
  exact S.dense_exhaust S.roofs.tail

public theorem roofLaws [ReductionTheory] : S.RoofLaws where
  covers h := by
    let := prob S
    obtain ⟨K,hK,p⟩ := S.dense_exhaust S.tailRoof
    exact ⟨K,hK,p _ h⟩
  compact {K} h H := by
    have hc : IsClosed {g : G | detNorm g = 1} := by
      simpa only [logDet_eq_one] using
        (isClosed_eq (continuous_logDet (n := S.n) (F := F)) (continuous_const (y := 1)))
    let U := {g : G | detNorm g = 1 ∧ MGL.finite g ∈ K ∧ height g ≤ H}
    have hu : IsCompact U := ((isCompact_height_le H).inter_left
      (h.isClosed.preimage continuous_finite)).inter_left hc
    have eq : S.roof K H = toAuto '' U := by
      ext
      exact exists_congr fun _ => and_comm
    rw [eq]
    exact hu.image continuous_toAuto
  tail := S.tailRoof
  move h _ h' := S.roof_move h h'

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
