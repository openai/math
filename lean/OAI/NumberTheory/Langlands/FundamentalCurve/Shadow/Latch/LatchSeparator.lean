module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchBurst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Separation

/-!
# Short-window separator by wire clipping
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Transverse Tower.Level

variable {L : T.Level}

private theorem into_box (co : L.Compress) (t : PointTest L.H)
    (X : B.R.N) (hx : t.tgt.rank = len B.R.N X) :
    ∃ D, Box L t.tgt.rank D ∧
      ∀ p : Point L.H, p D = (1 - t.resp p) * t.tgt.rank := by
  let f := t.src.map t.tgt t.f
  have hf := t.src.strict_map t.tgt t.f
  obtain ⟨W,hw,e,he⟩ := co.fit t.tgt X hx
  let Z := (show B.R.NG from X) ⊗ₒ W
  have kz : len B.R.N Z = t.tgt.rank := by
    change len B.R.N (X ⊗ₒ (show B.R.N from W)) = _
    rw [len_tObj, hx, show len B.R.N W = 1 from hw,mul_one]
  let U := L.wire W
  have one : U.rank = 1 := (L.wire_rank _).trans hw
  let g := (f ▷ₐ U.gen) ≫ₐ e.hom
  refine ⟨fee (t.src.tensor U) (L.wire Z) g,⟨Z,kz, _, Sb.proj_epic _⟩,?_⟩
  intro p
  rw [(valid p).post (hf.wr U) he,(valid p).wr hf U,one,mul_one,fee,t.src.im_map,
    t.resp_eq, Point.arrow,p.apply_bundle t.tgt.obj,t.tgt.rank_eq_rk,sub_mul,one_mul,
    div_mul_cancel₀ _ t.pos.ne',sub_sub_cancel]

public theorem separator [L.CompactLaws] [SlopeKit B.R] [EvalPointKit B.R]
    (co : L.Compress)
    (h : Strong (fun U : B.R.N.op => r B U.unop))
    (k : L.D.Structured)
    {C H : Set L.CompactPt} {v}
    (c : IsCompact C) (hv : ∀ x ∈ C, x.label = v)
    (hc : IsCompact H) (dj : Disjoint C H) :
    ∃ (V : L.H.Bundle) (E : L.H.C), FromOn V E ∧ 0 < V.rank ∧
      (∃ t, 0 < t ∧ ∀ x ∈ C, V.rank ≤ x.slope E t) ∧
      (∀ x ∈ H, x.point E = 0) := by
  obtain ⟨t,hi,lo⟩ := PointTest.exists_resp
    (hc.image CompactPt.continuous_point)
    (c.image CompactPt.continuous_point) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ le
      have e := CompactPt.point_injective (k.maximal x.pt y.point le)
      exact Set.disjoint_left.mp dj hx (e ▸ hy)) (1/10) (by norm_num)
  have pos : 0 < t.tgt.rank := t.tgt.rank_eq_rk.trans_gt t.pos
  obtain ⟨X,hx⟩ := h.all_sizes _ pos.le
  obtain ⟨D,d,b⟩ := into_box co t X.unop hx.symm
  have hi' x (hx : x ∈ C) : 9/10 * t.tgt.rank ≤ x.point D := by
    rw [b]
    exact mul_le_mul_of_nonneg_right (by linarith [lo x.point ⟨x,hx,rfl⟩]) pos.le
  have lo' x (hx : x ∈ H) : x.point D ≤ t.tgt.rank / 10 := by
    rw [b, show t.tgt.rank / 10 = 1/10 * t.tgt.rank by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [hi x.point ⟨x,hx,rfl⟩]) pos.le
  obtain ⟨n,hn,E,⟨Y,hy,e⟩,rest⟩ := burst h c hv pos d hi' lo'
  refine ⟨L.wire Y,E,e, ?_⟩
  rw [show (L.wire Y).rank = n from (L.wire_rank _).trans hy]
  exact ⟨hn,rest⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

