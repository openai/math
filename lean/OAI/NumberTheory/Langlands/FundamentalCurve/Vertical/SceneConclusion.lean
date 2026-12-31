module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WindowDiagScene

import OAI.NumberTheory.Langlands.FundamentalCurve.SeatResidue
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! # Diagonal lengths on coherent objects -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
open ArithmeticIntersections Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {L M : T.Level} {x : I} {y i : J}

private theorem mono {R : Arith} {W : Ac.{0}} [Tensor W]
    {F : TFun W R.B} {seat : Seat F}
    {p : Point R} (q : UniversalSpec seat.i p) {A : R.Bundle}
    {u : A.Cut} (hu : A.Rational u) :
    (q.F.map (A.sat u).incl).Monic := by
  have := hu.isSat.2
  refine ((len _).faithful_map_short (len_faithful _) q.rightExact (A.sat u).short ?_).monic
  rw [q.len_eq, q.len_eq, q.len_eq]
  exact p.probe.add (A.sat u).short

private theorem move_gap (D : T.DiagLaws y i)
    (m : Move T y x) (z : T.Z) (s : ℝ) {X} (a b : (T.prod J).pred X) :
    T.dGap x (m.f i) ((m.shift y)⁻¹ * z * m.shift i) (m.factor * s) (m.emb a) (m.emb b) =
      m.factor * T.dGap y i z s a b := by
  have h := D.dGap_reindex m.f ((m.shift y)⁻¹ * z * m.shift i) (m.factor * s)
    (T.act m.shift a) (T.act m.shift b)
  rw [m.maps] at h
  exact h.trans (D.dGap_act ..)

namespace Scene.Seen
variable {S : Scene y L .bare} (h : S.Seen)
include h

private theorem stage {X} (u : (S.bundle X).Cut) :
    (T.stages fun _ => L).mem (S.see u) := (h.shows _).mp ⟨u,rfl⟩

private theorem matchCut (hi : i ≠ y) (D : T.DiagLaws y i)
    (z : T.Z) {X} (u : (S.bundle X).Cut) :
    ∃ v,
      S.see (S.seat.cut v) = T.residue y i z (S.see u) ∧
      T.rGap y i z (S.see u) (S.see (S.seat.cut v)) = 0 ∧
      T.rGap y i z (S.see (S.seat.cut v)) (S.see u) = 0 := by
  have hm := (D.tangent z).mem (S.see u)
  obtain ⟨v,e⟩ := (h.horizon _).mpr ⟨D.residue_stages hi _ (h.stage u),hm⟩
  refine ⟨v,e,?_⟩
  simp only [e, Tower.rGap, (D.tangent z).fixed hm, gap_self, and_self]

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [HaveDiagActual] (hi : i ≠ y)
include hi

/-- Every address realized. -/
private theorem both [∀ R : Arith, R.TraceKit] [∀ R, EvalPointKit R] (z : T.Z) :
    (∀ s, Recital S.F (max s 0)
      (fun u v => T.dGap y i z s (S.see u) (S.see v)) (S.diagLen i z s)) ∧
    Recital S.F 1 (fun u v => T.rGap y i z (S.see u) (S.see v)) (S.diagPoint i z) := by
  obtain ⟨e,m,d,_,_,hm⟩ := h.realized
  obtain ⟨C,hC,hz⟩ := exists_compact_mem_nhds z
  let U : Profile.Cell T.K := ⟨C,hC.measurableSet,hC.closure⟩
  have pos : 0 < U.size := ENNReal.toReal_pos
    (MeasureTheory.Measure.measure_pos_of_mem_nhds _ hz).ne' hC.measure_lt_top.ne
  obtain ⟨ζ,ez⟩ := ((d.lines i hi).address U pos).exists_eq (mem_interior_iff_mem_nhds.mpr hz)
  change d.addr ζ = z at ez
  rw [← ez]
  constructor
  · intro s
    apply Classical.epsilon_spec
    exact ⟨_,(d.evalLaws ζ).trace_recital S.see m.toBasedTMap m.ranked (fun u => hm.cut u) s⟩
  · let p := fun a : Point S.R => Recital S.F 1
      (fun u v => T.rGap y i (d.addr ζ) (S.see u) (S.see v)) a
    apply Classical.epsilon_spec (p := p)
    exact ⟨_,(d.evalLaws ζ).point_recital S.see m.toBasedTMap m.ranked (fun u => hm.cut u)⟩

public theorem result [∀ R : Arith, R.TraceKit] [∀ R, EvalPointKit R]
    [IntervalAPI] [ClearAPI] (gen : S.F.FormGenerates false) :
    S.DiagLaws hi := by
  have D := T.diagLaws hi
  have r z := (h.both hi z).1
  have q z := (h.both hi z).2
  exact {
    continuous N := by
      obtain ⟨X,⟨p⟩⟩ := gen.gauge N
      simp_rw [fun z s => (r z s).gauge p]
      exact ((continuous_snd.max continuous_const).mul continuous_const).sub
        (D.continuous_dGap ..)
    lift {z w} e s := by
      funext N
      obtain ⟨X,⟨p⟩⟩ := gen.gauge N
      rw [(r z s).gauge p, (r w s).gauge p,
        D.dGap_lift hi e (h.stage p.u) (h.stage p.v)]
    point_lift {z w} e := by
      ext N
      obtain ⟨X,⟨p⟩⟩ := gen.gauge N
      rw [(q z).gauge p, (q w).gauge p, Tower.rGap, Tower.rGap,
        D.residue_lift hi e (h.stage p.u), D.residue_lift hi e (h.stage p.v)]
    eval {_ _ d _ m} hm _ _ ζ N s :=
      (r _ s).agree ((d.evalLaws ζ).trace_recital S.see m.toBasedTMap m.ranked
        (fun u => hm.cut u) s) gen N
    short N _ hK ε hε := by
      obtain ⟨X,⟨p⟩⟩ := gen.gauge N
      filter_upwards [D.dGap_short (S.see p.u) (S.see p.v) hK ε hε, self_mem_nhdsWithin]
        with s ea (hs : 0 < s) z hz
      rw [(r z s).gauge p, (q z).gauge p, max_eq_left hs.le, one_mul,
        sub_div, mul_div_cancel_left₀ _ hs.ne', sub_sub_sub_cancel_left, abs_sub_comm]
      exact ea z hz
    point_continuous N := by
      obtain ⟨X,⟨p⟩⟩ := gen.gauge N
      simp_rw [fun z => (q z).gauge p]
      exact continuous_const.sub (D.continuous_rGap ..)
    residue z := h.seat.exists_universal (q z) gen (by
      intro X u _
      obtain ⟨v,_,hv⟩ := h.matchCut hi D z u
      exact ⟨v,hv⟩)
    cut z f {X u} hu := by
      obtain ⟨v,e,k,l⟩ := h.matchCut hi D z u
      exact ⟨mono f hu, v, e, h.seat.universal_cut (q z) f hu k l⟩
    move {_ _ x _ U} hu {_ m f} hf z s N := by
      have j : m.f i ≠ x := (m.diag ⟨i,hi⟩).2
      refine (r z s).scale
        (((hu.both j _).1 _).precomp f hf.rank) gen m.factor ?_ ?_ N
      · rw [Move.factor, mul_max_of_nonneg _ _ (scale_pos _).le, mul_zero]
      intro X a b
      rw [hf.cut a, hf.cut b]
      exact move_gap D m z s _ _
  }

end Scene.Seen
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
