module

public import OAI.Yamabe.Surgery.ArcTorus.TubeParametrization
public import OAI.Yamabe.Surgery.Pants.CollarTopology

namespace OAI

/-! Small belts, branch overlaps, ear endpoint arithmetic. -/

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ArcTorus.TubeCharts
open Set Filter Topology

/-- Uniformly shrink two belts around their axes, so an arbitrary given germ
property holds for pairs of points in the belt. -/
theorem tubeDomain_pair {P : Coord → Coord → Prop}
    (h : ∀ x ∈ axis, ∀ y ∈ axis, ∀ᶠ z in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ tubeDomain r, ∀ y ∈ tubeDomain r, P x y := by
  have hc : IsClosed {w : ℝ × Coord | w.2 ∈ closedTubeDomain w.1} :=
    (isClosed_le continuous_snd.fst.fst.abs continuous_fst).inter
      (isClosed_le continuous_snd.snd.fst.abs continuous_fst)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ closedTubeDomain 1 ×ˢ closedTubeDomain 1,
      z.1 ∈ closedTubeDomain r → z.2 ∈ closedTubeDomain r → P z.1 z.2 := by
    refine ((closedTubeDomain_compact 1).prod (closedTubeDomain_compact 1))
      |>.eventually_forall_of_forall_eventually ?_
    intro z _
    have hcon : IsClosed {w : ℝ × (Coord × Coord) |
        w.2.1 ∈ closedTubeDomain w.1 ∧ w.2.2 ∈ closedTubeDomain w.1} :=
      (hc.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
        (hc.preimage (continuous_fst.prodMk continuous_snd.snd))
    by_cases hz : z.1 ∈ closedTubeDomain 0 ∧ z.2 ∈ closedTubeDomain 0
    · rw [show closedTubeDomain 0 = axis by ext; simp [closedTubeDomain, axis]] at hz
      exact ((continuous_snd.continuousAt.eventually (h _ hz.1 _ hz.2))).mono
        fun _ hw _ _ => hw
    · exact (hcon.isOpen_compl.eventually_mem hz).mono fun _ hw h1 h2 =>
        False.elim (hw ⟨h1, h2⟩)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [he, gt_mem_nhds zero_lt_one] with r hr hr1 x hx y hy
  exact hr (x, y)
    ⟨tubeDomain_subset_closedTubeDomain _ (tubeDomain_mono hr1.le hx), tubeDomain_subset_closedTubeDomain _ (tubeDomain_mono hr1.le hy)⟩
    (tubeDomain_subset_closedTubeDomain _ hx) (tubeDomain_subset_closedTubeDomain _ hy)

theorem tubeDomain_single {P : Coord → Prop}
    (h : ∀ x ∈ axis, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ tubeDomain r, P x :=
  (tubeDomain_pair (P := fun x _ => P x)
    fun x hx _ _ => continuous_fst.continuousAt.eventually (h x hx)).mono
    fun _ hr x hx => hr x hx x hx

/-- Ear tips/endpoints. Minus (-1/4) false; plus (+1/4) true. -/
def edgeEndpoint : Bool → ℝ
  | false => -(1/4)
  | true => 1/4

theorem tip_abs (i : Bool) : |edgeEndpoint i| = 1/4 := by cases i <;> norm_num [edgeEndpoint]

theorem exists_tip {s : ℝ} (hs : |s| = 1 / 4) : ∃ i, s = edgeEndpoint i := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/4)).mp hs with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- Reflection across an ear tip. -/
def mirror (i : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1, 2*edgeEndpoint i - x.2)

theorem toTubeCoordinates_mirror (i : Bool) (x : ℝ × ℝ) (c : ℝ × UnitAddCircle) :
    toTubeCoordinates false (x, c) = toTubeCoordinates true (mirror i x, c) := by
  cases i
  · simp only [toTubeCoordinates, mirror, edgeEndpoint, neg_neg]
    rw [show 1/2 - (2 * (-(1/4)) - x.2) = x.2 + 1 by ring,
      AddCircle.coe_add_period]
  · simp only [toTubeCoordinates, mirror, edgeEndpoint, neg_neg]
    rw [show 1/2 - (2 * (1/4) - x.2) = x.2 by ring]

theorem toTubeCoordinates_tip (i : Bool) (p : ℝ) (c : ℝ × UnitAddCircle) :
    toTubeCoordinates false ((p, edgeEndpoint i), c) = toTubeCoordinates true ((-p, edgeEndpoint i), c) := by
  rw [toTubeCoordinates_mirror i, show mirror i (p, edgeEndpoint i) = (-p, edgeEndpoint i) by
    simp only [mirror]
    rw [two_mul, add_sub_cancel_right]]

private abbrev fundamentalInterval := Ico (-(1/2:ℝ)) (-(1/2) + 1)

private theorem toTubeCoordinates_turn (b : Bool) {x y : ChartDomain}
    (hx : x.1.2 ∈ fundamentalInterval) (hy : y.1.2 ∈ fundamentalInterval)
    (he : toTubeCoordinates b x = toTubeCoordinates b y) : x = y := by
  obtain h1 := congrArg (·.1.1) he
  obtain h2 := congrArg (·.1.2) he
  obtain h3 := congrArg Prod.snd he
  apply Prod.ext _ (by simpa only [toTubeCoordinates_snd] using h3)
  apply Prod.ext
  · cases b <;> simpa only [toTubeCoordinates, neg_inj] using h1
  · apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
    cases b
    · exact h2
    · simpa only [toTubeCoordinates, AddCircle.coe_sub, sub_right_inj] using h2

private theorem mem_turn {r x : ℝ} (hr : r < 1/4) (hx : |x| ≤ 1/4 + r) :
    x ∈ fundamentalInterval := by
  rw [abs_le] at hx
  constructor <;> linarith

theorem toTubeCoordinates_same {r : ℝ} (hr : r < 1/4) (b : Bool) {x y : ChartDomain}
    (hx : |x.1.2| ≤ 1/4 + r) (hy : |y.1.2| ≤ 1/4 + r)
    (he : toTubeCoordinates b x = toTubeCoordinates b y) : x = y :=
  toTubeCoordinates_turn b (mem_turn hr hx) (mem_turn hr hy) he

private theorem exists_mirror (x : ℝ × ℝ) (hx : x.2 ∈ fundamentalInterval) :
    ∃ i, (mirror i x).2 ∈ fundamentalInterval := by
  obtain ⟨hx₁, hx₂⟩ := hx
  rcases le_or_gt x.2 0 with h | h
  · exact ⟨false, by change -(1/2) ≤ 2 * (-(1/4)) - x.2; linarith,
      by change 2 * (-(1/4)) - x.2 < -(1/2)+1; linarith⟩
  · exact ⟨true, by change -(1/2) ≤ 2 * (1/4) - x.2; linarith,
      by change 2 * (1/4) - x.2 < -(1/2)+1; linarith⟩

theorem toTubeCoordinates_diff {r : ℝ} (hr : r < 1/4) {x y : ChartDomain}
    (hx : |x.1.2| ≤ 1/4 + r) (hy : |y.1.2| ≤ 1/4 + r)
    (he : toTubeCoordinates false x = toTubeCoordinates true y) :
    ∃ i, y = (mirror i x.1, x.2) ∧ |x.1.2 - edgeEndpoint i| ≤ r := by
  obtain ⟨i, hi⟩ := exists_mirror x.1 (mem_turn hr hx)
  have hy' : y = (mirror i x.1, x.2) :=
    toTubeCoordinates_turn true (mem_turn hr hy) hi (he.symm.trans (toTubeCoordinates_mirror i _ _))
  subst y
  refine ⟨i, rfl, ?_⟩
  cases i <;> simp only [edgeEndpoint, mirror, abs_le] at hx hy ⊢ <;>
    constructor <;> linarith

/-! ## Cuff overlap of the two ear branches -/
open Klein (bd C width)
open Pants (seamChart cuff dev seamDomain)

def lip : Bool → Fin 3
  | false => 1
  | true => 2

/-- Marked angle on the joining cuff, for ear momentum p and cuff momentum d. -/
def angle : Bool → ℝ → ℝ → UnitAddCircle
  | false, p, d => ↑(-(1/2 + dev p d) : ℝ)
  | true, p, d => ↑(1/2 + dev p d : ℝ)

private def gap : Bool → ℝ × ℝ → ℝ
  | false, x => bd x.1 (- x.2)
  | true, x => bd x.1 x.2

private theorem gap_tip (i : Bool) (p : ℝ) : gap i (p, edgeEndpoint i) = 0 := by
  cases i <;> simp [gap, edgeEndpoint, bd]

private theorem gap_mirror (i : Bool) (x : ℝ × ℝ) :
    gap i (mirror i x) = -gap i x := by
  cases i <;> simp only [gap, bd, mirror, edgeEndpoint, neg_sq]
  · rw [show C * (1/4 - -(2 * (-(1/4)) - x.2)) = -(C * (1/4 - -x.2)) by ring,
      Real.sinh_neg, mul_neg]
  · rw [show C * (1/4 - (2 * (1/4) - x.2)) = -(C * (1/4 - x.2)) by ring,
      Real.sinh_neg, mul_neg]

private theorem continuous_gap (i : Bool) : Continuous (gap i) := by
  cases i <;> unfold gap bd <;> fun_prop

private theorem angle_mirror (i : Bool) (p d : ℝ) :
    angle i (-p) (-d) = -angle i p d := by
  have h : dev (-p) (-d) = -dev p d := by
    simp only [dev, neg_sq, neg_div, Real.arsinh_neg]
  have h' : (↑(1/2 + dev (-p) (-d) : ℝ) : UnitAddCircle) =
      -(↑(1/2 + dev p d : ℝ) : UnitAddCircle) := by
    rw [h, show 1/2 + -dev p d = -(1/2 + dev p d) + 1 by ring,
      AddCircle.coe_add_period, AddCircle.coe_neg]
  cases i
  · simpa only [angle, AddCircle.coe_neg] using congrArg Neg.neg h'
  · exact h'

theorem angle_ne (i : Bool) : angle i 0 0 ≠ 0 := by
  have h : dev 0 0 = 0 := by simp [dev]
  have h' : (↑(1/2 : ℝ) : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico]
    · norm_num
    · constructor <;> norm_num
  cases i
  · simpa only [angle, h, add_zero, AddCircle.coe_neg, ne_eq, neg_eq_zero] using h'
  · simpa only [angle, h, add_zero] using h'

theorem zero_width : |(0 : ℝ)| < width := by norm_num [width]
theorem width_pos : 0 < width := by simpa only [abs_zero] using zero_width

private theorem seamChart_gap (i : Bool) {x : ℝ × ℝ} (hx : x ∈ seamDomain)
    (hd : |gap i x| < width) :
    seamChart 0 x = cuff (lip i) (gap i x, angle i x.1 (gap i x)) := by
  cases i
  · refine (Pants.seamChart_eq_cuff_start 0 hx hd).mpr ⟨rfl, ?_⟩
    change (↑(-(1 / 2 + dev x.1 (gap false x)) : ℝ) : UnitAddCircle) =
      ↑(-(1/4) - dev x.1 (gap false x) - 1/4 : ℝ)
    congr 1
    ring
  · refine (Pants.seamChart_eq_cuff_finish 0 hx hd).mpr ⟨rfl, ?_⟩
    change (↑(1 / 2 + dev x.1 (gap true x) : ℝ) : UnitAddCircle) =
      ↑(1/4 + dev x.1 (gap true x) - -(1/4) : ℝ)
    congr 1
    ring

/-- Ear hits the cuff precisely. -/
theorem seamChart_tip (i : Bool) {p : ℝ} (hp : |p| < width) :
    seamChart 0 (p, edgeEndpoint i) = cuff (lip i) (0, angle i p 0) := by
  have he := seamChart_gap i (x := (p, edgeEndpoint i))
    (Pants.mem_seamDomain hp (tip_abs i).le) (by rw [gap_tip]; exact zero_width)
  rw [gap_tip] at he
  exact he

/-- Near the tips, reflected ears have matching cuff coordinates. -/
theorem paired_tips {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (i : Bool) (x : ℝ × ℝ),
      |x.1| < r → |x.2 - edgeEndpoint i| ≤ r →
      ∃ d : ℝ × UnitAddCircle, |d.1| < a ∧
        seamChart 0 x = cuff (lip i) d ∧ seamChart 0 (mirror i x) = cuff (lip i) (-d) := by
  rw [eventually_all]
  intro i
  have h0 : (0, edgeEndpoint i) ∈ seamDomain := Pants.mem_seamDomain zero_width (tip_abs i).le
  have mir : Tendsto (mirror i) (𝓝 (0, edgeEndpoint i)) (𝓝 (0, edgeEndpoint i)) := by
    have c : Continuous (mirror i) := by unfold mirror; fun_prop
    simpa [mirror, two_mul] using (c.tendsto (0, edgeEndpoint i))
  have h : ∀ᶠ x in 𝓝 (0, edgeEndpoint i), x ∈ seamDomain ∧ mirror i x ∈ seamDomain ∧
      |gap i x| < min width a :=
    (Pants.isOpen_seamDomain.eventually_mem h0).and
      ((mir.eventually (Pants.isOpen_seamDomain.eventually_mem h0)).and
        ((isOpen_lt (continuous_gap i).abs continuous_const).eventually_mem
          (by simpa [gap_tip] using And.intro width_pos ha)))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with r hr x hp hs
  have hx : dist x (0, edgeEndpoint i) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero] using
      And.intro (hp.trans hr) (hs.trans_lt hr)
  obtain ⟨hx, hm, hd⟩ := hb hx
  obtain ⟨hd, ha'⟩ := lt_min_iff.mp hd
  refine ⟨_, ha', seamChart_gap i hx hd, ?_⟩
  rw [seamChart_gap i hm (by rw [gap_mirror, abs_neg]; exact hd), gap_mirror]
  rw [show (mirror i x).1 = -x.1 by rfl, angle_mirror]
  rfl

theorem edge_chart {y : Pants} (hy : y ∈ Pants.core) (h : y ∈ Pants.edge 0) :
    ∃ s, |s| ≤ 1/4 ∧ y = seamChart 0 (0, s) := by
  have h0 : Pants.seamDepth 0 y = 0 := (Pants.edge_iff 0 y).mp h
  have hb : y ∈ Pants.seamCollar 0 := h0.trans_lt width_pos
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ seamDomain, y = seamChart 0 x :=
    ⟨_, Pants.inverseSeamChart_mem 0 y hb, (Pants.seamChart_inverseSeamChart 0 y hb).symm⟩
  refine ⟨x.2, (Pants.seamChart_core 0 hx).mp hy, ?_⟩
  rw [← ((Pants.seamChart_edge 0 0 hx).mp h).2, Prod.mk.eta]

end Yamabe.Surgery.ArcTorus.TubeCharts

end

end

end OAI
