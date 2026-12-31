module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.MarkerTranslate
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Placement
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TotalZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugePeel
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.RecordSize
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Calibration above Artin levels from balanced markers. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith WireSys.SubRightAct TimeGroup

variable {B : Base} [B.R.NeutralTensor] [TotalOnKit B.R] {F : GField}
    {L : ℝ} {t : Tape B.P L} {l : t.Label F.G}
    {m : PrimeMotion B.P F.G} (h : OrbitScene l m)


public structure Mixed {R : Arith} (g : Gauge R) (i : TMap R B.R) (v) (s u) : Prop where
  pure : v = none → g.Tight i (B.compact v) s u
  two : v ≠ none → g.Two i (B.compact v) (B.compact none) s u u

section
variable (p : B.Prelim)
include h p

public theorem mixed (hb : (B.artin F).BraidLaw l)
    {v s u w A C} (b : Balanced l v s u w A C)
    {R : Arith} (g : Gauge R) (i : TMap R B.R)
    (r : l.Record w A C (i.c g.U.quot)) (rk : g.B.rank = t.mult * A.mass) :
    Mixed (B := B) g i v s u := by
  have bet (e : (B.compact v).Eval) : g.Between i e s u :=
    ⟨by rw [rk, b.lower r (.inl rfl) e], b.upper r v e⟩
  have := r.isTorsion (h.sup_kernel b.ok)
  have ha := isBoundedSize_residual p.coprime
  have hr := (ha.iso (r.iso.some.trans (h.braid_record b.ok).iso.some.symm)).trans
    (hb.size ha b.ok)
  rw [p.exhausts F ⟨A.interaction_nonneg C, hb.interaction b.ok⟩, mul_zero,
    Arith.residual, sub_eq_zero, tsum_eq_sum (s := {v,none})] at hr
  · constructor
    · rintro rfl
      exact ⟨by simpa [Gauge.Spends] using hr.symm, bet⟩
    · exact fun hv => ⟨by simpa [hv] using hr.symm, bet, b.upper r none⟩
  · intro j n
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
    exact (Place.total_zero_iff ..).mpr (b.outside r n.1 n.2)

end
variable (h' : OrbitScene l (B.artin F))
variable (p : B.Prelim)
variable {G : Type} [Group G] [TopologicalSpace G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (d : D.Structured)
    {q : TimeGroup G →* TimeGroup F.G} (a : D.QuotientAction (B.artin F).D q)
    (sc : ∀ z, scale (q z) = scale z)
    [B.Valid] [SlopeTensor B.R] [HaveDepthPair]

include h' p d a sc

theorem mixed_all (v) {s u : ℝ} (hs : 0 < s) (hu : s < u) :
    ∃ g : Gauge (D.sub.horiz false).R, ∀ {z i}, D.Placement z i →
      Mixed (B := B) g i v (z.scale*s) (z.scale*u) := by
  obtain ⟨w,A,C,b,k⟩ := h'.balanced v hs hu
  obtain ⟨w0,wa,wc⟩ := b.ok.width
  have rk := h'.rank wa.le
  have pa := h'.mem (h'.neutral w0) wa
  have pc := h'.mem (h'.neutral w0) wc
  obtain ⟨g,gr,r⟩ := d.descend_gauge (a.sub_le pa) (a.sub_le pc)
    (h'.rational b.ok.left w0) (h'.rational b.ok.right w0)
    (rk.trans_lt (sub_lt_self _ (mul_pos h'.mult_pos b.pos))) (h'.sup_kernel b.ok)
  refine ⟨g, ?_⟩
  intro z i hi
  rw [← sc z]
  have r' := hi.record r
  rw [a.eval z pa, a.eval z pc, h'.action _ wa, h'.action _ wc] at r'
  refine h'.mixed p h'.braid (k (q z)) _ _ r' (gr.trans ?_)
  exact show (t.T w).rank - _ = _ from by rw [rk, Profile.mass_right, sub_sub_cancel]

theorem tight_all (v) {s u : ℝ} (hs : 0 < s) (hu : s < u) :
    ∃ g : Gauge (D.sub.horiz false).R, ∀ {z i}, D.Placement z i →
      g.Tight i (B.compact v) (z.scale*s) (z.scale*u) := by
  obtain ⟨g,hg⟩ := h'.mixed_all p d a sc v hs hu
  by_cases hv : v = none
  · exact ⟨g, fun hi => (hg hi).pure hv⟩
  obtain ⟨k,hk⟩ := h'.mixed_all p d a sc none (hs.trans hu) (lt_add_one _)
  exact ⟨g.peel k, fun hi => Gauge.Two.peel hi.rank ((hg hi).two hv)
    ((hk hi).pure rfl) (p.coprime hv) (mul_nonneg (scale_pos _).le (hs.trans hu).le) le_rfl⟩

public theorem calibrated [BasedLiftAPI false] [BasedUniqueAPI] [BasedTestAPI]
    (s : D.ScalesDegree) (val : (D.sub.horiz false).Valid false) (v) :
    D.Calibrated (B.compact v) := by
  refine ⟨d.toSeparated, fun z => ?_⟩
  have i := placement_one d.toWspLaws
  have j := placement d.toWspLaws s val z
  refine ⟨_, ⟨z.scale_pos, i.rank, j.rank, ?_, ?_⟩, fun _ => ⟨.refl _⟩⟩
  · intro X; erw [j.deg X, i.deg X, scale_one, one_mul]
  · intro _ _ lo hi
    obtain ⟨g,hg⟩ := h'.tight_all p d a sc v lo hi
    exact ⟨g, by simpa using! hg i, hg j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
