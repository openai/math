module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Routes
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Level navigation for signals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Forms _root_.CategoryTheory
open scoped Ac InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (L : T.Level)

abbrev realizeT : TMap L.H B.R := (L.horiz false).realize.toTMap
abbrev realizeM : AddMap L.H B.R := L.realizeT.toAddMap

lemma realizeBeam :
    Beam L.scalarHom (RingHom.id _) L.realizeM 1 1 0 where
  rp := zero_lt_one
  cp := zero_lt_one
  between := between_of_map (fun a X => by
    erw [show _ = _ from L.realizeT.cT.map_tScalar _ X.obj, ← TMap.kMap_eq,
      show L.realizeT.kMap (L.scalarHom a) = a from L.realize_scalarHom a]
    rfl)
  rank P := by rw [one_mul]; exact (L.horiz false).realize.rank_eq P
  deg X := by
    simpa only [mul_zero, one_mul, zero_mul, add_zero] using! (L.horiz false).realize.deg_eq X

variable {L} {A C : CommAlgCat.{0} B.k}

abbrev realizeSignal (x : Signal L.scalarHom A) : Signal (R := B.R) (RingHom.id _) A :=
  x.map L.realizeM L.realizeBeam.between

abbrev trT (z : L.Z) := (L.D.translate false z).toTMap
abbrev trM (z : L.Z) := (trT z).toAddMap

lemma trBetween (z : L.Z) : Between L.scalarHom L.scalarHom (trM z) :=
  between_of_map (fun a X => by
    erw [show _ = _ from (trT z).cT.map_tScalar _ X.obj, ← TMap.kMap_eq,
      show (trT z).kMap (L.scalarHom a) = _ from L.kMap_self (L.D.translate false z) _]
    rfl)

abbrev trSignal (x : Signal L.scalarHom A) (z : L.Z) :=
  x.map (trM z) (trBetween z)

/-- Translation hypotheses on the fixed horizontal. -/
class Zoom (L : T.Level) : Prop where
  trBeam (z : L.Z) : Beam L.scalarHom L.scalarHom (trM z) 1 (TimeGroup.scale z) 0

export Zoom (trBeam)

variable [SecondCountableTopology T.K] [Points B.k] [Points.HeightAPI B.k]
  [L.CoreScores] [L.Stable] [L.Routes]

lemma route_tr [L.Zoom] {x : Signal L.scalarHom A} (hx : x.Good)
    (z : L.Z) (a : Phi A) :
    L.route (trSignal x z) a = L.stPull z (L.route x a) := by
  obtain ⟨p,hp,eq,-⟩ := via_port hx
  have key := L.route_echo.beam_eq L.route_echo hx hp (p := a) (q := a)
    (DFunLike.congr_fun eq a) (trT z) (trBeam z)
  let t := trSignal p.signal z
  let m := L.D.translate false z
  let e := m.giso p.wire
  let q : L.Port A :=
    ⟨p.wire, (t.replace (L.wire p.wire) e).act⟩
  have he : t.carrier.Rat (L.wire p.wire) e.hom :=
    Bundle.rat_map t.carrier (L.wire p.wire) (m.ciso p.wire).hom
  have ht : t.Good := hp.map (trBeam z)
  have hq : q.signal.Good := ht.replace _ e he
  calc
    _ = L.route t a := key
    _ = L.route q.signal a := (L.route_echo.change_eq ht _ e he a).symm
    _ = L.stPull z (L.route p.signal a) := by
      rw [← p.eq_route hp, ← q.eq_route hq]
      unfold Port.vector
      have eq' : q.out = L.wires.translate z p.out (p.out_rat hp) := by
        ext x
        change L.liftArrow (m.arrow (p.signal.hom x)) =
          L.liftArrow (m.arrow (L.downArrow (L.liftArrow (p.signal.hom x))))
        rw [down_liftArrow]
      rw [eq']
      exact (@Wires.Frame.Good.stPull_vWire _ _ _ _ _ _ L.wires _ _ _ L.frame L.score
        (inferInstanceAs (Scores.HasStPull (d := B.model) L.score)) L.frame_good _
        (p.out_pos hp) z _ (p.out_rat hp) a).symm
    _ = _ := by rw [eq]

variable {M : T.Level} [M.CoreScores] [M.Stable] [M.Routes] [T.CoherentSt]

omit [Points.HeightAPI B.k] [L.Stable] [L.Routes] [M.Stable] [M.Routes] in
private lemma port_up (h : L ≤ M) (p : L.Port A) (hp : p.signal.Good) :
    ∃ q : M.Port A, q.signal.Good ∧
      (∀ a, stIncl h (p.vector a) = q.vector a) ∧
      (realizeSignal p.signal).Matches (realizeSignal q.signal) (𝟙 _) := by
  have hr : (M.wires.meter p.wire).Rational p.out :=
    fun a => CoherentSt.wire_mono h (p.out_rat hp a)
  obtain ⟨σ, he⟩ := M.plug_lift p.out hr
  let q : M.Port A := ⟨p.wire, σ⟩
  change q.out = p.out at he
  refine ⟨q, q.good_of_out (p.out_pos hp) (by rw [he]; exact hr), ?_, ?_⟩
  · intro a
    rw [Port.vector, Port.vector, he]
    exact stIncl_vWire h (p.out_pos hp) (p.out_rat hp) a
  let X := (realizeSignal p.signal).carrier
  let Y := (realizeSignal q.signal).carrier
  let Z := B.R.ofNG p.wire
  let m := (L.horiz false).realize
  let n := (M.horiz false).realize
  let e : IsoA X.gen Z.gen := m.giso p.wire
  let f : IsoA Y.gen Z.gen := n.giso q.wire
  have re : X.Rat Z e.hom := Bundle.rat_map X Z (m.ciso p.wire).hom
  have rf : Y.Rat Z f.hom := Bundle.rat_map Y Z (n.ciso q.wire).hom
  refine ⟨e.trans f.symm, re.seq rf.inv, fun a => ?_⟩
  let x := m.g.map (p.signal.hom a)
  let y := n.g.map (q.signal.hom a)
  have hh : f.inv ≫ₐ y ≫ₐ f.hom = e.inv ≫ₐ x ≫ₐ e.hom :=
    DFunLike.congr_fun he a
  change x ≫ₐ e.hom ≫ₐ f.inv = (e.hom ≫ₐ f.inv) ≫ₐ y
  rw [← e.inv_isIso.cancel_left, ← f.hom_isIso.cancel_right]
  simpa using hh.symm

attribute [local instance] InnerProductSpace.complexToReal

variable [Signal.Prices (R := B.R) (RingHom.id _)]

/-- Compare different levels in ambient realized arithmetic. -/
lemma cross_realize (h : L ≤ M) {x : Signal L.scalarHom A} {y : Signal M.scalarHom C}
    (hx : x.Good) (hy : y.Good) (a b) :
    (realizeSignal x).cross (realizeSignal y) a b =
      ⟪stIncl h (L.route x a), M.route y b⟫_ℝ := by
  obtain ⟨p,hp,Z,hz,he⟩ := exists_proxy_match hx
  obtain ⟨q,hq,hv,he'⟩ := port_up h p hp.good
  rw [hp.eq_route hx, ← p.eq_route hp.good, hv, q.eq_route hq, M.route_echo.inner hq hy]
  have i := hx.map L.realizeBeam
  have j := hy.map M.realizeBeam
  have r : 0 < (L.realizeM.bundle Z).rank := by
    rw [L.realizeBeam.bundle_rank, one_mul]
    exact hz
  have k := (i.left r).cross_matches j (hp.good.map L.realizeBeam)
    (he.map_spect L.realizeT _) a b
  rw [Phi.map_id, i.cross_spect₁ j r] at k
  have k' := (hp.good.map L.realizeBeam).cross_matches j (hq.map M.realizeBeam) he' a b
  rw [Phi.map_id] at k'
  exact (k'.trans k).symm.trans
    ((hq.cross_map hy M.realizeT M.realizeBeam a b).trans (one_mul _))
