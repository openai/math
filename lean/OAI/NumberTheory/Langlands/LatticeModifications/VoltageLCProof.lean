module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Rolling
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VoltageLC
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-!
# Voltage is locally constant
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Step

open AlgebraicGeometry.Langlands

open Topology Filter _root_.OAI.NumberTheory.Langlands.Witt
open scoped Berk Witt.Bounded.SupNorm

variable {p n : ℕ} [Fact p.Prime] {E K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  [CharP K p] [PerfectRing K p]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "B" => WB p K
local notation "M" => MF p K
local notation "N" => MF p (Ban K A)

open Edge

variable {s : Step n E} {t : Tag p K}

omit [IsAlgClosed K] in
private lemma zip (g : Gauge n E B) (hg : Gauge.Congr (Ideal.span {t.mer}) g 1) :
    ∃ a : s.Edge t.mer, src a = g ∧ ∀ e hi, a.pitch e hi = 0 := by
  rw [Gauge.congr_iff] at hg
  obtain ⟨a,rfl⟩ : ∃ a : s.Edge t.mer, src a = g := by
    rw [Edge.exists_src_iff]
    intro i
    have hne : (i.1.val : Fin n) ≠ i.2.val := by
      exact fun h => i.2.2 (h ▸ i.1.2)
    specialize hg s.factor i.1 i.2
    rwa [map_one,Pi.one_apply,Matrix.one_apply_ne hne,sub_zero,Ideal.mem_span_singleton] at hg
  refine ⟨a,rfl,fun e hi => ?_⟩
  have h : notes s t e hi a = notes s t e hi 1 := by
    ext i j
    rw [notes_apply,notes_apply,map_one,← sub_eq_zero,← map_sub]
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hg e i j)
    rw [hy,map_mul,show t.theta t.mer = 0 from t.theta_alpha,zero_mul]
  simp [pitch,h]

lemma voltage_rolling [Finite E] (x : Gauge n E N) (z : A →ₐ[K] K)
    (h : s.Sound t (Gauge.map (merEval p z) x)) :
    ∀ᶠ w in 𝓝 z,
      s.voltage t (Gauge.map (merEval p w) x) = s.voltage t (Gauge.map (merEval p z) x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := ((Gauge.map MF.ofWB a.src)⁻¹).exists_pole
  filter_upwards [x.rolling t b z] with w hw
  obtain ⟨g,hg,hw⟩ := hw
  obtain ⟨u,rfl,hu⟩ := zip (s := s) g hg
  have h : s.Adapts t (Gauge.map (merEval p w) x * Gauge.map MF.ofWB u.src) a :=
    (hw.mul_right hb).pole ha (by simp)
  have e : Changes u (Gauge.map (merEval p w) x) _ := rfl
  rw [(e.symm.adapts_mul h).voltage,ha.voltage,pitch_mul,pitch_inv,hu,neg_zero,add_zero]

end Step

namespace Wall

open scoped AlgebraicGeometry.Langlands.Berk

theorem voltageLC : VoltageLC where
  locallyConstant := by
    intro R S F C _ _ _ _ _ _ _ x i s
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h := (x.renders z i).sound ((x.strings z i.1).modifies i.2)
    rw [Scene.Path.evalTune,Scene.MerTune.tail_map] at h
    filter_upwards [Step.voltage_rolling (x.tune.tail i) z h] with w hw
    have he : x.voltage i w = x.voltage i z := by
      simp only [Scene.Path.voltage,Scene.Path.evalTune,Scene.MerTune.voltage,
        Scene.MerTune.tail_map]
      exact hw
    rwa [Set.mem_preimage,he]

end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
