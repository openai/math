module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneSlice
public import OAI.NumberTheory.Langlands.BraidSupport
import OAI.NumberTheory.Langlands.Profile.Spot
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
At a Lie-level scene, at any ambient place and evaluation, strictly
positive contact at that evaluation implies nongeneric tangent.
Whenever nongeneric, identify contact-depth support with
the stabilizer of this tangent.

The two claims isolate the only ambiguity: zero contact everywhere
permits either generic tangent, or nongeneric tangent with trivial
stabilizer.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve Profile Set Filter Topology
open scoped NNReal

namespace Profile.ContactTest

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] in
theorem cover_gap {b : Profile G} (hb : b.ContactTest) :
    ∃ c : Profile G, c.ContactTest ∧ ∀ ε : ℝ≥0, 0 < ε → (b + ε • c).Covers b.shadow := by
  obtain ⟨c, hc, -, he, -⟩ := exists_bump b.hasCompactSupport hb.off isOpen_univ
    (subset_univ _)
  refine ⟨c, hc, fun ε hε p hp => ?_⟩
  refine (b.le_of_shadow hp hb.continuous.continuousAt).trans_lt ?_
  change b p.1 < b p.1 + ε * c p.1
  simpa [he _ (b.fst_shadow hp)] using hε

omit [IsTopologicalGroup G] in
theorem bump_cover {b : Profile G} (hb : b.ContactTest) :
    ∃ c : Profile G, c.ContactTest ∧ c.Covers b.shadow := by
  obtain ⟨_,hc,h⟩ := hb.cover_gap
  exact ⟨_, hb.add (hc.smul _), h _ one_pos⟩

/-- Geometric kernel of erosion: cover of translated shadow implies
an erosion test around that translation. -/
theorem exists_grow [SecondCountableTopology G]
    {z : TimeGroup G} (hz : z ≠ 1) {A C : Profile G}
    (hc : LowerSemicontinuous C) (hcov : C.Covers (A.right z).shadow) :
    ∃ b : Profile G, b.ContactTest ∧ 0 < b z ∧ C.Covers (grow A.shadow b.shadow) := by
  obtain ⟨b,hb⟩ := fillsRoofs_continuous (isRoof_spot z)
  rw [shadow_right_grow] at hcov
  obtain ⟨n,hc₁,hc₂⟩ := ((((ShrinksTo.const _ _).grow hb.shrinks A.isRoof_shadow.compact
    isCompact_singleton).covers hc hcov).and (hb.eventually_tsupport
      (isOpen_compl_singleton (x := 1)) (by simpa using hz.symm))).exists
  exact ⟨_, ⟨hb.good n, fun h => hc₂ h rfl⟩, hb.covers n _ rfl, hc₁⟩

end Profile.ContactTest

namespace FundamentalCurve.OrbitScene

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}
    (h : OrbitScene l m)
    [SlopeKit B.R] [EvalPointKit B.R]
    {v : B.R.Place} {e : v.Eval}

include h

theorem ng_of_pos {b : Profile G} (hb : b.ContactTest)
    (hp : 0 < m.contactDepth e b) :
    ¬(m.D.restrictSpec e.point).IsGeneric := by
  obtain ⟨d, hd, hcov⟩ := hb.bump_cover
  obtain ⟨_,_,_,ok,hpos,-,-,-,hc,-⟩ := h.braid.marker hb hd hcov
  obtain ⟨g, -, hg⟩ := h.gauge ok hpos
  intro hn
  have hp' : 0 < (m.D.restrictSpec e.point) g.U.quot := by
    change 0 < e.point ((m.horiz false).realize.c g.U.quot)
    exact (mul_pos h.mult_pos hpos).trans_le (h.point_record_lower e ok.left ok.right
      ok.width.2.1 (hg.realize h.spec.toWspLaws) hb hc hp)
  exact hp'.ne' ((hn _).trans (m.H.rk_eq_zero.mpr g.torsion))

variable {z : TimeGroup G}

theorem ng_of_mem (hz : z ∈ m.depthSupport e) (hne : z ≠ 1) :
    ¬(m.D.restrictSpec e.point).IsGeneric := by
  obtain ⟨_, hb, -, hp⟩ := PrimeMotion.exists_depth_pos hz hne univ_mem
  exact h.ng_of_pos hb hp

variable {x : m.Pt} (he : m.D.restrictSpec e.point = x.toPoint)
include he

theorem wsp_of_mem (hz : z ∈ m.depthSupport e) {A : Profile G}
    (ha : IsGroupTest A.toFun) {w} (hw : A.mass < w) (n : (t.T w).Neutral) :
    m.D.wsp x (X := n.inN) (l.kernel w A) = m.D.wsp (z • x) (X := n.inN) (l.kernel w A) := by
  by_cases h1 : z = 1
  · rw [h1, one_smul]
  let C := A.right z
  have hc := h.smooth_right ha z
  have hw' : C.mass < w := by simpa [C]
  obtain ⟨D,hd⟩ := h.fill C.isRoof_shadow
  have eq : hd.roof.profile = C := by
    ext
    exact C.roof_shadow_eq (h.smooth_cont hc).continuousAt
  have ht := hd.tendsto_mass
  rw [eq, show C.mass = _ from A.mass_right z] at ht
  let W (y : m.Pt) := m.D.wsp y (X := n.inN) (l.kernel w A)
  have rwk (y : m.Pt) : rk (W y) = (t.T w).rank - t.mult * A.mass :=
    (h.spec.wsp_rank y (h.mem n hw)).trans (h.rank hw.le)
  have hle : (t.T w).rank - t.mult * A.mass ≤ rk (W x ⊓ W (z • x)) := by
    apply le_of_tendsto (tendsto_const_nhds.sub (ht.const_mul t.mult))
    filter_upwards [ht.eventually (gt_mem_nhds hw)] with i hi
    rw [← h.rank hi.le, ← h.spec.wsp_rank x (h.mem n hi)]
    apply rk_mono
    refine le_inf ?_ ?_
    · obtain ⟨_, hb, hp, hcov⟩ := ContactTest.exists_grow h1 (hd.lsc i) (hd.covers i)
      exact h.wsp_lower he (h.prep.smooth ha) (h.prep.smooth (hd.good i)) hw hi hb hcov
        (hz _ hb hp) n
    · unfold W
      rw [h.spec.wsp_smul x z (h.mem n hw), h.action n hw z]
      exact h.spec.wsp_mono x (h.mem n hi) (h.mem n hw') <|
        h.packet.anti (P₀ := .tape) (A.mass_nonneg.trans hw.le) (eq.symm.trans_le (hd.le i))
  exact (eq_of_le_of_rk_ge inf_le_left ((rwk _).trans_le hle)).symm.trans
    (eq_of_le_of_rk_ge inf_le_right ((rwk _).trans_le hle))

theorem smul_of_mem (hz : z ∈ m.depthSupport e) : z • x = x := by
  obtain ⟨A, ha⟩ := h.fill (isRoof_spot 1)
  refine (h.det x (z • x) ?_).symm
  intro U hU c hc
  obtain ⟨i,hi⟩ := (ha.thin_one hU hc).exists
  refine ⟨A i, ha.mass_pos i, hi, ?_⟩
  exact ((eventually_gt_atTop _).mono fun w hw => h.wsp_of_mem he hz (ha.good i) hw).frequently

omit he [SlopeKit B.R] [EvalPointKit B.R] in
theorem plateau_fix {d : Profile G} (hd : d.ContactTest) (hp : 0 < d z) :
    ∃ w A C, l.BraidOK w 0 A C ∧ d.Covers (upper A C) ∧
      ∃ N : m.H.C, IsTorsion N ∧ l.Record w A C ((m.horiz false).realize.c N) ∧ ∃ c, 0 < c ∧
        ∀ x : m.Pt, z • x = x → x N = c := by
  obtain ⟨A, ha⟩ := h.fill (isRoof_spot 1)
  obtain ⟨i, hi⟩ := ((ha.spot_upper z).covers hd.continuous.lowerSemicontinuous
    (by simpa [Covers])).exists
  obtain ⟨w, hw⟩ := exists_gt (0 + (A i).right z + A i).mass
  have ok : l.BraidOK w 0 (A i) ((A i).right z) :=
    ⟨h.prep.zero, h.prep.smooth (ha.good i), h.prep.smooth (h.smooth_right (ha.good i) z),
      hi.upper_inf hd.at_one, hw⟩
  obtain ⟨g, -, hg⟩ := h.gauge ok (ha.mass_pos i)
  refine ⟨_, _, _, ok, hi, _, g.torsion, hg.realize h.spec.toWspLaws,
    _, mul_pos h.mult_pos (ha.mass_pos i), fun x hx => ?_⟩
  have hgap := hg.wsp_gap h.spec.toWspLaws x
  have hfix := h.spec.wsp_smul x z (h.mem (h.neutral ok.width.1) ok.width.2.1)
  rw [h.action _ ok.width.2.1, hx] at hfix
  rw [← hfix, gap_self] at hgap
  change 0 = (t.T w).rank - rk (l.kernel w (A i)) - x g.U.quot at hgap
  rw [h.rank ok.width.2.1.le, sub_sub_cancel] at hgap
  exact (sub_eq_zero.mp hgap.symm).symm

omit he [SlopeKit B.R] [EvalPointKit B.R] in
theorem detects_fix {d : Profile G} (hd : d.ContactTest) (hp : 0 < d z) (hx : z • x = x) :
    ∃ w A C, l.BraidOK w 0 A C ∧ d.Covers (upper A C) ∧
      ∃ N : m.H.C, IsTorsion N ∧ l.Record w A C ((m.horiz false).realize.c N) ∧ 0 < x N := by
  obtain ⟨_, _, _, ok, hc, _, ht, hr, _, hp, hv⟩ := h.plateau_fix hd hp
  exact ⟨_, _, _, ok, hc, _, ht, hr, (hv x hx).symm ▸ hp⟩

theorem depthSupport_iff : z ∈ m.depthSupport e ↔ z • x = x := by
  refine ⟨h.smul_of_mem he, fun hx d hd hp => pos_iff_ne_zero.mpr fun hz => ?_⟩
  obtain ⟨_, _, _, ok, hc, N, -, hr, hn⟩ := h.detects_fix hd hp hx
  have hv := h.record_upper e ok hr hd hc (s := 0) (by simp [hz])
  apply hn.ne'
  rw [← he]
  change e.point _ = _
  rw [e.point_apply]
  exact (e.done_iff ..).mp hv

end FundamentalCurve.OrbitScene
end OAI.NumberTheory.Langlands
