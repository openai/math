module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAssembly
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.Calibrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Paid
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Thin
import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Scalar calibrators from the supplied tape. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ScalarArtin

variable {B : Base} [B.R.Ambient]
    {W : WireClass B.R} {U : B.R.wires.Sub}
    [ResolutionAPI false]

local notation "H" => W.horiz U false

theorem thin_gauge {X} (p q : (W.restrict U).sys.pred X)
    (hp : (W.ofN X).Rational p.val) (hq : (W.ofN X).Rational q.val)
    (hpos : rk p < (W.ofN X).rank) (ht : p.val ⊔ q.val = ⊤) :
    ∃ g : Gauge (H).R, g.B.rank = (W.ofN X).rank - rk p ∧
      OverlapRecord (W.ofN X) p.val q.val ((H).realize.c g.U.quot) := by
  have v := W.valid_horiz U
  have rat (r : (W.restrict U).sys.pred X) (hr : (W.ofN X).Rational r.val) :
      ((H).bundle X).Rational ((H).cut r) := by
    apply Bundle.d_ne_bot.mp
    exact (v.d_eq r).trans_ne (Bundle.d_ne_bot.mpr hr)
  have rank : ((H).bundle X).rank = (W.ofN X).rank :=
    ((H).realize.rank_eq _).symm.trans (B.R.rank_iso ((H).realize.giso X))
  have rk' : rk ((H).cut p) = rk p := (H).emb.rk_app p
  have sup : p ⊔ q = ⊤ := (W.restrict U).incl.injective ht
  obtain ⟨g,r,m⟩ := OverlapRecord.gauge (rat p hp) (rat q hq)
    (by rw [rk',rank]; exact hpos)
    (((H).emb.app_sup _ _).symm.trans ((congrArg (H).cut sup).trans (H).emb.app_top))
  rw [rk',rank] at r
  have e := m.map (H).realize.toBasedAddMap
  rw [v.realize_cut, v.realize_cut] at e
  exact ⟨_,r,e⟩

variable [B.Valid] [TotalOnKit B.R] [SlopeTensor B.R] [HaveDepthPair]

theorem payScene (p : B.Prelim)
    {m : PrimeMotion B.P G} {t : Tape B.P (1/50)} {l : t.Label G} (h : OrbitScene l m)
    (b : (B.artin F).BraidLaw l) (inc : m.D.sub ≤ U) (hw : W.HasTape t)
    (v) {s t' : ℝ} (hs : 0 < s) (hst : s < t') :
    ∃ g : Gauge (H).R, g.Tight (H).realize.toTMap (B.compact v) s t' := by
  have mix (j) {s u : ℝ} (hs : 0 < s) (hu : s < u) :
      ∃ g : Gauge (H).R, OrbitScene.Mixed (B := B) g (H).realize.toTMap j s u := by
    obtain ⟨w,A,C,d,-⟩ := h.balanced j hs hu
    obtain ⟨wp,a,c⟩ := d.ok.width
    have r := h.rank a.le
    have n := h.neutral wp
    let X : W.N := ⟨_,hw wp⟩
    obtain ⟨g,e,m⟩ := thin_gauge (X := X) (U := U)
      ⟨_,inc (h.mem n a)⟩ ⟨_,inc (h.mem n c)⟩
      (h.rational d.ok.left wp) (h.rational d.ok.right wp)
      (r.trans_lt (sub_lt_self _ (mul_pos h.mult_pos d.pos)))
      (h.sup_kernel d.ok)
    exact ⟨g,h.mixed p b d _ _ m
      (e.trans (show (t.T w).rank - rk (l.kernel w A) = _ from by rw [r, sub_sub_cancel]))⟩
  obtain ⟨g,hg⟩ := mix v hs hst
  by_cases hv : v = none
  · exact ⟨_,hg.pure hv⟩
  obtain ⟨k,hk⟩ := mix none (hs.trans hst) (lt_add_one _)
  exact ⟨_, Gauge.Two.peel (H).realize.rank_eq (hg.two hv)
    (hk.pure rfl) (p.coprime hv) (hs.trans hst).le le_rfl⟩

open Jet

public theorem pay [GenericAPI] [SlotJetAPI] [SetupAPI] [PacketAPI] [KernelAPI]
    [SingleLevelActionAPI] [BandAPI] [KernelDeterminationAPI] [HaveLieSpectrum]
    [ContactTheory] [BraidPrepTheory] [PrelimTheory] [TransitionAPI]
    [PNT.PrimeTheorem] [ScalarLevelAPI] [ArtinLevelAPI]
    (k : Paid W U) (v) {s t' : ℝ} (hs : 0 < s) (hst : s < t') :
    ∃ g : Gauge (H).R, g.Tight (H).realize.toTMap (B.compact v) s t' := by
  obtain ⟨t,e,f,hw⟩ := k.tape
  have p := e.trivial_phase G
  have hm := p.isLevel f
  have tr : B.P.scalarMotion.Transition (PrimeMotion.trivial B.P G t.uses) (TimeGroup.map 1) :=
    ⟨TimeGroup.TimePreserving.map _,Filter.Eventually.of_forall fun _ _ =>
      Prod.ext rfl (Subsingleton.elim ..)⟩
  exact payScene (B.prelim) (sceneWitness hm f p).toOrbitScene
    ((ContactTheory.contactLaw (ArtinLevelAPI.level B F)).braid
      ⟨f,_,p,Filter.Eventually.of_forall fun _ => Subsingleton.elim ..⟩)
    ((tr.quotient (ScalarLevelAPI.level B) hm).sub_le.trans k.sub) hw v hs hst

end OAI.NumberTheory.Langlands.FundamentalCurve
