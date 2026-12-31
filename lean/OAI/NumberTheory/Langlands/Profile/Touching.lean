module

public import OAI.NumberTheory.Langlands.Profile.OpenStep
public import OAI.NumberTheory.Langlands.TimeGroup.Arch
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas

/-! ## Divergence at a contact point -/

namespace OAI.NumberTheory.Langlands.Profile
open TimeGroup Multiplicative _root_.MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma large (c : G) {D H : ℝ} (hD : 0 < D) (hH : 0 < H) (L : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u < D ∧
        L < ∫ z, openLeg u D (1 : G) H z ∂archLambda c := by
  obtain ⟨s,hp,hs,t⟩ := exists_seq_strictAnti_tendsto' (α := ℝ) hD
  have ub : Ioo 0 D ⊆ ⋃ n, Ioo (s n) D := fun _ hx =>
    let ⟨n,hn⟩ := (t.eventually (eventually_lt_nhds hx.1)).exists
    mem_iUnion.mpr ⟨n,hn,hx.2⟩
  have high : ENNReal.ofReal (L/H) < ⨆ n, plusMeasure (Ioo (s n) D) := by
    have m : Monotone fun n => Ioo (s n) D := fun _ _ h =>
      Ioo_subset_Ioo (hp.antitone h) le_rfl
    rw [← m.measure_iUnion]
    refine lt_of_lt_of_le ?_ (measure_mono ub)
    rw [plusMeasure_Ioo hD]; exact ENNReal.ofReal_lt_top
  obtain ⟨n,h⟩ := lt_iSup_iff.mp high
  refine ⟨s n, (hs n).1, (hs n).2, ?_⟩
  rw [coe_openLeg, integral_indicator (isOpen_legSet ..).measurableSet,
    setIntegral_const, smul_eq_mul, max_eq_left hH.le, ← div_lt_iff₀ hH, measureReal_def]
  have fin : archLambda c (legSet (s n) D 1) < ∞ := by
    refine lt_of_le_of_lt (measure_mono subset_closure)
      ((finiteOffOne_archLambda c).lt_top (compact_legSet ..) ?_)
    rw [closure_legSet (hs n).2]
    exact fun k => not_le.mpr (hs n).1 k.1.1
  apply lt_of_not_ge
  intro lo
  have := ENNReal.ofReal_le_ofReal lo
  rw [ENNReal.ofReal_toReal fin.ne, archLambda_apply _ (isOpen_legSet ..).measurableSet] at this
  refine h.not_ge (le_trans (measure_mono ?_) (le_trans le_self_add this))
  exact fun x hx => ⟨hx,rfl⟩

variable [Finite G]

/-- A positive-mass piece below A whose kernel mark against C can be
forced to arbitrary lower depth by a successful erosion test. -/
@[expose] public def Leaks (c : G) (A C : Profile G) : Prop :=
  ∀ L : ℝ, ∃ X U : Profile G, X.OpenStep ∧ X ≤ A ∧ 0 < X.mass ∧
    1 ∉ tsupport U ∧ C.Covers (grow X.shadow U.shadow) ∧
    L < ∫ z, U z ∂archLambda c

private lemma leak (c : G) {A C : Profile G} {a b x y s t : ℝ} {g : G}
    (hab : a < b) (hxy : x < y) (hs : 0 < s) (ht : 0 < t)
    (h : x ∈ Icc a b)
    (hA : openLeg a b g s ≤ A)
    (hC : openLeg x y g t ≤ C) : Leaks c A C := by
  intro L
  obtain ⟨D,p,r⟩ := exists_between (sub_pos.mpr hxy)
  let H := (t/3) * Real.exp a
  have pH : 0 < H := mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨u, pu, ub, hi⟩ := large c p pH L
  have m : max a (x-u) < min b (y-D) :=
    max_lt (lt_min hab (by linarith [h.1]))
      (lt_min (by linarith [h.2]) (by linarith))
  obtain ⟨i,k,m'⟩ := exists_between m
  obtain ⟨j,l,m''⟩ := exists_between m'
  obtain ⟨ia,ix⟩ := max_lt_iff.mp k
  obtain ⟨jb,jy⟩ := lt_min_iff.mp m''
  have pos := lt_min hs (show 0 < t/3 by linarith)
  refine ⟨openLeg i j g _, _, .leg l pos, le_trans ?_ hA, mass_openLeg_pos l pos, ?_, ?_, hi⟩
  · intro z
    by_cases hz : z ∈ legSet i j g
    · have h' : z ∈ legSet a b g := ⟨Ioo_subset_Ioo ia.le jb.le hz.1, hz.2⟩
      rw [openLeg_of_mem hz pos.le, openLeg_of_mem h' hs.le]
      exact min_le_left ..
    rw [coe_openLeg, indicator_of_notMem hz]
    exact Profile.nonneg _ _
  · rw [tsupport_openLeg ub pH]; exact fun d => pu.not_ge d.1.1
  rw [covers_grow]
  intro p hp q hq
  obtain ⟨d,⟨ai,bj⟩,pg⟩ := le_of_mem_shadow_leg hp pos.le
  obtain ⟨e,⟨d1,d2⟩,q1⟩ := le_of_mem_shadow_leg hq pH.le
  have g : p.1*q.1 ∈ legSet x y g :=
    ⟨show p.1.1.toAdd + q.1.1.toAdd ∈ Ioo x y from ⟨by linarith, by linarith⟩,
      show p.1.2 * q.1.2 = g by rw [pg,q1,mul_one]⟩
  refine lt_of_lt_of_le ?_ (hC _)
  rw [openLeg_of_mem g ht.le]
  have qlt : q.2 / scale p.1 ≤ t/3 :=
    (div_le_iff₀ (scale_pos _)).mpr (e.trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ia.le.trans ai)) (by linarith))
  linarith [d.trans (min_le_right ..)]

public theorem leaks_touch (c : G) {A C : Profile G} (ha : A.OpenStep) (hc : C.OpenStep)
    (h : ¬Disjoint (tsupport A) (tsupport C)) : Leaks c A C ∨ Leaks c C A := by
  obtain ⟨z,p,q⟩ := not_disjoint_iff.mp h
  obtain ⟨a,b,s,ab,hs,⟨az,zb⟩,hA⟩ := ha.exists_leg p
  obtain ⟨x,y,t,xy,ht,⟨xz,zy⟩,hC⟩ := hc.exists_leg q
  rcases le_total a x with l|l
  · exact .inl (leak c ab xy hs ht ⟨l,xz.trans zb⟩ hA hC)
  · exact .inr (leak c xy ab ht hs ⟨l,az.trans zy⟩ hC hA)

end OAI.NumberTheory.Langlands.Profile
