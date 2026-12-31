module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.ImprintGap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Match

/-!
# Producing a stamp from matching
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter
open scoped Topology

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [r.Match] [(duo T).Complete]

private theorem exists_extension (w : NNReal) (x : r.Pan X) :
    ∃ z, ∀ s : ℕ → Motif T X, Tendsto (fun n => r.pan (s n)) atTop (𝓝 x) →
      Tendsto (fun n => r.imprint w (s n)) atTop (𝓝 z) := by
  by_cases h : r.Woven x
  · obtain ⟨t,k⟩ := h.approx
    have hc : CauchySeq (fun n => r.imprint w (t n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp k.cauchySeq ε hε
      exact ⟨N,fun i hi j hj => (r.dist_imprint_le ..).trans_lt (hN i hi j hj)⟩
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨z,fun s a => hz.congr_dist ?_⟩
    apply squeeze_zero (fun _ => dist_nonneg) (fun _ => r.dist_imprint_le w _ _)
    simpa only [dist_self] using k.dist a
  · exact ⟨⊥,fun s a => (h (r.isClosed_woven.mem_of_tendsto a
      (.of_forall fun _ => r.woven_pan _))).elim⟩

private def extension : r.Stamping X := fun w x => (r.exists_extension w x).choose

private theorem converges (w : NNReal) {x : r.Pan X} {s : ℕ → Motif T X}
    (a : Tendsto (fun n => r.pan (s n)) atTop (𝓝 x)) :
    Tendsto (fun n => r.imprint w (s n)) atTop (𝓝 (r.extension w x)) :=
  (r.exists_extension w x).choose_spec s a

private theorem stamps_extension [r.M.R.IsDense] [A.Unit] :
    r.Stamps (X := X) r.extension where
  gap_le w x y hx hy := by
    obtain ⟨s,a⟩ := hx.approx
    obtain ⟨t,b⟩ := hy.approx
    have hu := (continuous_gap.tendsto _).comp
      ((r.converges w a).prodMk_nhds (r.converges w b))
    have hv := (continuous_gap.tendsto _).comp (a.prodMk_nhds b)
    exact le_of_tendsto_of_tendsto' hu hv (fun n => r.gap_imprint_le w (s n) (t n))
  inf w x y hx hy := by
    obtain ⟨s,a⟩ := hx.approx
    obtain ⟨t,b⟩ := hy.approx
    have hu := r.converges w (s := fun n => (s n).meet (t n)) (a.inf_nhds b)
    simp only [imprint_meet] at hu
    let := RankMetric.topologicalLattice ((duo T).pred (A.tapeWire w ⊗ₒ X))
    exact tendsto_nhds_unique hu ((r.converges w a).inf_nhds (r.converges w b))
  rad {w v} h i x hx := by
    obtain ⟨s,a⟩ := hx.approx
    apply tendsto_nhds_unique _ (r.converges w a)
    apply (((duo T).continuous_pre _).tendsto _ |>.comp (r.converges v a)).congr'
    exact .of_forall fun n => r.rad_imprint h i (s n)
  red {p} {w} h d := by
    apply tendsto_nhds_unique (r.converges w (s := fun _ => .red p d) tendsto_const_nhds)
    simp only [r.imprint_broad (s := .red p d) h, pattern_red]
    exact tendsto_const_nhds
  rank {p} {w} h x hx := by
    obtain ⟨s,hs,a⟩ := hx.approx
    apply tendsto_nhds_unique ((continuous_rk.tendsto _).comp (r.converges w a))
    have c : Continuous (fun z : r.Pan X => w * (duo T).mass X - z.colen) :=
      continuous_const.sub (continuous_const.sub continuous_rk)
    apply ((c.tendsto x).comp a).congr'
    exact .of_forall fun n => (r.rk_imprint h (hs n).le).symm

public theorem stamped_of_match [r.M.R.IsDense] [A.Unit] : r.Stamped where
  exists_stamps _ := ⟨_,r.stamps_extension⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
