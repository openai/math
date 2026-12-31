module

public import OAI.NumberTheory.Langlands.SceneSupport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointContinuity
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw
import Mathlib.Topology.Algebra.Order.Archimedean

/-! For finite colors an atomless mean contact measure forces
all times at every evaluation with nonzero depth.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith _root_.MeasureTheory Profile Filter Set Topology
open scoped ENNReal

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G} (h : OrbitScene l m)
    [SlopeKit B.R] [EvalPointKit B.R] [CompactSpace m.Spec]
    {v : B.R.Place} {e : v.Eval} {x : m.Pt} (he : m.D.restrictSpec e.point = x.toPoint)

include h he

theorem tangent_continuousAt :
    ContinuousAt (fun e : v.Eval => m.D.restrictSpec e.point) e := by
  refine Point.continuousAt_of_maximal (fun X => ?_) (he.symm ▸ h.spec.maximal x)
  change LowerSemicontinuousAt (fun e : v.Eval => e.point ((m.horiz false).realize.c X)) _
  simp_rw [Place.Eval.point_apply]
  exact Place.Eval.lowerSemicontinuous_slope _ _ _ _

theorem depthSupport_local [DiscreteTopology G] :
    ∀ᶠ d in 𝓝 e, m.depthSupport d = m.depthSupport e := by
  have ho := WireSys.SubRightAct.Pt.embedding.isOpenMap _
    (h.spec.orbit x _ ((isOpen_discrete ({1} : Set G)).preimage continuous_snd))
  filter_upwards [(h.tangent_continuousAt he).eventually (ho.mem_nhds
    ⟨_, ⟨1, rfl, rfl⟩, by simp [he]⟩)] with d hd
  obtain ⟨_, ⟨z,hz,rfl⟩, heq⟩ := hd
  change z.2 = 1 at hz
  ext g
  rw [h.depthSupport_iff heq.symm, h.depthSupport_iff he, ← mul_smul,
    show g * z = z * g from Prod.ext (mul_comm ..) (by simp [hz]),
    mul_smul]
  simp

omit he
variable [DiscreteTopology G] (hf : m.FiniteDepth v)
    {μ : Measure (TimeGroup G)} (hm : FiniteOffOne μ)
    (mean : ∀ b : Profile G, b.ContactTest →
      (∫⁻ e, m.contactDepth e b ∂v.law) = ∫⁻ z, ENNReal.ofReal (b z) ∂μ)

include hf hm mean

theorem depthSupport_pos {z} (hz : z ∈ m.depthSupport e) (hne : z ≠ 1) :
    0 < μ (m.depthSupport e) := by
  obtain ⟨b, hb, hle, heq, -⟩ := ContactTest.exists_bump (isCompact_singleton (x := z))
    hne.symm isOpen_univ (subset_univ _)
  have hp := hz b hb (by rw [heq z rfl]; exact one_pos)
  obtain ⟨r,hr,hr'⟩ := exists_between hp
  let x : m.Pt := ⟨_, h.ng_of_pos hb hp⟩
  obtain ⟨V,hV,oV,hVe⟩ := mem_nhds_iff.mp
    ((h.depthSupport_local (x := x) rfl).and ((h.contact.continuous_depth _ b).continuousAt
      |>.eventually (lt_mem_nhds hr')))
  have hpos : 0 < r * v.law V := ENNReal.mul_pos hr.ne' (oV.measure_pos _ ⟨_,hVe⟩).ne'
  have : IsFiniteMeasure (μ.restrict (tsupport b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hm.lt_top b.hasCompactSupport hb.off⟩
  suffices r * v.law V ≤ μ.restrict (tsupport b) (m.depthSupport e) from
    (hpos.trans_le this).trans_le (Measure.restrict_le_self ..)
  rw [measure_eq_iInf_isOpen _ (μ.restrict (tsupport b))]
  refine le_iInf fun U => le_iInf fun hu => le_iInf fun ho => ?_
  have hs : IsCompact (tsupport b ∩ m.depthSupport e) :=
    b.hasCompactSupport.inter_right (m.isClosed_depthSupport e)
  obtain ⟨c,hc,-,hce,hcs⟩ := ContactTest.exists_bump hs (fun h => hb.off h.1)
      ho (inter_subset_right.trans hu)
  have low (e') (he' : e' ∈ V) : r ≤ m.contactDepth e' (b ⊓ c : Profile G) := by
    obtain ⟨hw,hpos'⟩ := hV he'
    refine hpos'.le.trans (h.contact.depth_le_on_support e' hf hb (hb.inf hc) ?_)
    intro y hy
    change _ ≤ min (b y) (c y)
    refine le_min le_rfl ?_
    by_cases hyb : b y = 0
    · exact hyb.le.trans (c.nonneg _)
    rw [hce y ⟨subset_tsupport _ hyb, hw ▸ hy⟩]
    exact hle y
  classical
  rw [Measure.restrict_apply ho.measurableSet]
  calc
    _ = ∫⁻ y, V.indicator (fun _ => r) y ∂v.law := by
      rw [lintegral_indicator oV.measurableSet, setLIntegral_const]
    _ ≤ ∫⁻ y, m.contactDepth y (b ⊓ c : Profile G) ∂v.law := by
      apply lintegral_mono
      intro y
      by_cases h : y ∈ V
      · simpa [h] using low y h
      · simp [h]
    _ = _ := mean _ (hb.inf hc)
    _ ≤ ∫⁻ y, (U ∩ tsupport b).indicator (fun _ => 1) y ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (min (b y) (c y)) ≤ _
      by_cases h : 0 < min (b y) (c y)
      · rw [indicator_of_mem (show y ∈ U ∩ tsupport b from
          ⟨hcs (subset_tsupport _ (lt_min_iff.mp h).2.ne'),
           subset_tsupport _ (lt_min_iff.mp h).1.ne'⟩)]
        simpa using ENNReal.ofReal_le_ofReal ((min_le_left ..).trans (hle y))
      · simp [ENNReal.ofReal_of_nonpos (not_lt.mp h)]
    _ = _ := by
      rw [lintegral_indicator (ho.measurableSet.inter (isClosed_tsupport _).measurableSet),
        setLIntegral_const, one_mul]

variable [NullSingletonClass μ]

theorem depthSupport_time [Finite G] {z} (hz : z ∈ m.depthSupport e) (hne : z ≠ 1)
    (a : Multiplicative ℝ) : (a,1) ∈ m.depthSupport e := by
  have hp := h.depthSupport_pos hf hm mean hz hne
  let x : m.Pt := ⟨_, h.ng_of_mem hz hne⟩
  let W := MulAction.stabilizer (TimeGroup G) x
  have eq : m.depthSupport e = ↑W := Set.ext fun _ => h.depthSupport_iff (x := x) rfl
  have hW : IsClosed (W : Set (TimeGroup G)) := eq ▸ m.isClosed_depthSupport e
  let H := W.comap (MonoidHom.inl _ _)
  let : OrderTopology (Multiplicative ℝ) := inferInstanceAs (OrderTopology ℝ)
  rcases H.dense_or_cyclic with hd|⟨s, hs⟩
  · rw [eq]
    exact (show IsClosed (H : Set (Multiplicative ℝ)) from hW.preimage
      (continuous_id.prodMk continuous_const)).closure_subset (hd a)
  exfalso
  have hH : (H : Set (Multiplicative ℝ)).Countable := by
    rw [hs, ← Subgroup.zpowers_eq_closure]
    exact countable_range _
  have hslice (g : G) : {y | y ∈ W ∧ y.2 = g}.Countable := by
    rcases ({y | y ∈ W ∧ y.2 = g} : Set (TimeGroup G)).eq_empty_or_nonempty with he|⟨y,hy,rfl⟩
    · rw [he]; exact countable_empty
    refine (hH.image (fun a => (a, 1) * y)).mono ?_
    rintro z ⟨hz,hzy⟩
    have e : (z.1 / y.1, (1 : G)) = z / y :=
      Prod.ext rfl (by simp [hzy])
    refine ⟨z.1 / y.1, ?_, by simp [e]⟩
    show (_,1) ∈ W
    rw [e]
    exact W.div_mem hz hy
  have hc : (W : Set (TimeGroup G)).Countable := by
    apply (countable_iUnion hslice).mono
    intro y hy
    exact mem_iUnion.mpr ⟨_, hy, rfl⟩
  rw [eq, hc.measure_zero μ] at hp
  exact hp.false

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
