module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.AG.MiniSprout
import OAI.NumberTheory.Langlands.WindowRain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SurfaceRain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.RainField
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.DewSheaf
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Inflation stays charted -/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Langlands.AG Space _root_.CategoryTheory

lemma sky {k : Type} [Field k] [ChartedAPI k] {X Y : Space k} {f : X ⟶ Y}
    {s : Set Y.Pt} (hy : PerfectQP Y) (hs : IsOpen s) (iso : IsoAbove f s) :
    ∃ (V : Space k) (v : V ⟶ X), PQPChart (v ≫ f) ∧
      ptMap f ⁻¹' s ⊆ Set.range (ptMap v) := by
  have sq := pb.isPullback f (Y.onSet s).ι
  have := iso.base_isIso sq (range_ptMap_onSet s).subset
  refine ⟨_,pb.fst f (Y.onSet s).ι,?_,?_⟩
  · rw [sq.w]
    have op := (OpenImm.of_isIso (pb.snd f (Y.onSet s).ι)).comp (openImm_onSet hs)
    exact ⟨hy.openImm op,op.etale⟩
  · rw [sq.range_ptMap,range_ptMap_onSet]

namespace Reed
variable {R : Roster} {S : Shape R} {r : Reed S}


lemma Valid.land_cover [ChartedAPI R.k] (h : r.Valid) (hl : PerfectQP R.line) :
    ∃ (U : Space R.k) (u : U ⟶ r.layer.space), PQPChart (u ≫ r.layer.forget) ∧
      r.layer.genericᶜ ⊆ Set.range (ptMap u) := by
  obtain ⟨U,i,hi,surj⟩ := h.chart.atlas
  let b := i ≫ r.base
  let u : R.line ×ₛ U ⟶ r.layer.space :=
    prod.lift prod.fst (prod.snd ≫ i) ≫ r.insert
  refine ⟨_,u,⟨hl.prod hi.domain,?_⟩,?_⟩
  · have eq : u ≫ r.layer.forget = prod.lift prod.fst (prod.snd ≫ b) := by
      exact congrArg (prod.lift prod.fst (prod.snd ≫ i) ≫ ·) r.insert_forget
    rw [eq]
    refine ChartedAPI.etale_base (g := _) (h.etale hi) (v:=prod.snd) (u:=prod.snd) ?_
    refine isPullback_of_app rfl (fun _ _ _ he k => Prod.ext (by have t := congrArg Prod.fst k;exact t) he) ?_
    exact fun A x y e => ⟨(y.1,x),rfl,Prod.ext rfl e⟩
  · rw [← Layer.sp_range]
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ : p ∈ Set.range (ptMap (pb.fst r.openDry i)) := by
      rw [(pb.isPullback ..).range_ptMap]
      exact surj _
    cases q with
    | point A x t =>
      refine ⟨point (r.layer.t.app x.1.1.val,x.1.2) t,congrArg (point · t) ?_⟩
      exact (congrArg (fun y => r.insert.app (_,y)) x.2.symm).trans (r.insert_zero _)


public lemma Valid.inflates [ChartedAPI R.k] [ChartedExtra R.k] [EtaleSourceAPI R.k]
    (h : r.Valid) (hl : PerfectQP R.line) (ha : PerfectQP (S.atlas r.level))
    (hd : OpenImm (Space.diagonal r.base)) : r.layer.Valid := by
  have := h.chart.fpqcSheaf
  have := hl.charted.fpqcSheaf
  have := ha.charted.fpqcSheaf
  have iso := r.iso
  have hy := hl.prod ha
  obtain ⟨V,v,hv,cv⟩ := sky hy
    ((R.open_generic hl).preimage (continuous_ptMap _)) iso
  obtain ⟨U,u,hu,cu⟩ := h.land_cover hl
  have cov (x : r.layer.space.Pt) :
      x ∈ Set.range (ptMap u) ∪ Set.range (ptMap v) :=
    (em (x ∈ r.layer.generic)).elim (fun hx => .inr (cv (by erw [Set.mem_preimage,Set.mem_preimage,← ptMap_comp];exact hx))) (fun hx => .inl (cu hx))
  have hc : CompactSpace r.layer.space.Pt := by
    have := hu.domain.qcSepScheme
    have := hv.domain.qcSepScheme
    refine ⟨?_⟩
    rw [← Set.eq_univ_of_forall cov]
    exact (isCompact_range (continuous_ptMap _)).union (isCompact_range (continuous_ptMap _))
  obtain ⟨ch,m⟩ := mini_sprout r.fpqc hc hy (r.diagonal (r.layer.sp_closed hl) hd)
    (fun x => (cov x).elim (fun hx => ⟨_,_,hu,hx⟩) (fun hx => ⟨_,_,hv,hx⟩))
  exact ⟨ch,fun _ _ c => (m c).etale,iso⟩

end Reed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
