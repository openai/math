module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Visits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Pool

/-! If two places have the same bills through every shift, their observations agree. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

open MeasureTheory.Langlands
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Filter Topology WireSys.SubRightAct

variable {D : Venue L}
    {R S : Arith} {i : Map L.H R} {j : Map L.H S} {v : R.Place} {w : S.Place}

structure Twin (i : Map L.H R) (j : Map L.H S) (v : R.Place) (w : S.Place) : Prop where
  weight : w.weight = v.weight
  bill (M) {s} : 0 ≤ s →
    S.deg (j.c M ⊗ₒ (w.lock s).quot) = R.deg (i.c M ⊗ₒ (v.lock s).quot)

variable [SlopeTensor R] [SlopeTensor S]

lemma Twin.funded (t : Twin i j v w) (h : Area.Funded i v) : Area.Funded j w := by
  intro s r hs hsr
  obtain ⟨g,m,c⟩ := h _ _ hs hsr
  refine ⟨g, ?_, by rwa [t.weight]⟩
  let z := g.B.rank * s
  let f := fun e : w.Eval => e.trace (j.c g.U.quot) s
  have cf : Continuous f := Place.Eval.continuous_trace ..
  have le (e) : f e ≤ z := by
    calc
      f e ≤ e.slope (j.c g.U.quot) 0 * s := (e.trace_bounds _ hs.le).2
      _ ≤ z := mul_le_mul_of_nonneg_right
        ((Area.Backdrop.ofTMap j.toTMap j.rank_eq).gauge_slope_le g e _) hs.le
  intro e
  change z ≤ f e
  by_contra! low
  have i : (∫ a, f a ∂w.rawLaw) < ∫ _, z ∂w.rawLaw := by
    have k : Integrable f w.rawLaw :=
      cf.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← sub_pos, ← integral_sub (integrable_const z) k]
    exact integral_pos_of_integrable_nonneg_nonzero (continuous_const.sub cf)
      ((integrable_const z).sub k) (fun _ => sub_nonneg.mpr (le _))
      (sub_pos.mpr low).ne'
  simp only [f, ← w.integral_lock _ hs.le, t.bill _ hs.le, v.integral_lock _ hs.le] at i
  rw [integral_const, w.real_rawLaw, t.weight, ← v.real_rawLaw, ← integral_const] at i
  exact i.not_ge (integral_mono (integrable_const _)
    (Place.Eval.continuous_trace .. |>.integrable_of_hasCompactSupport (.of_compactSpace _)) m)


variable [HavePointCore]

lemma Twin.law (t : Twin i j v w) {x : v.Eval → L.Pt} {y : w.Eval → L.Pt}
    (cx : Continuous x) (cy : Continuous y)
    (hx : ∀ e X, x e X = e.slope (i.c X) 0)
    (hy : ∀ e X, y e X = e.slope (j.c X) 0) :
    w.rawLaw.map y = v.rawLaw.map x := by
  have : (v.rawLaw.map x).InnerRegular := .map_of_continuous cx
  have : (w.rawLaw.map y).InnerRegular := .map_of_continuous cy
  refine Lens.measure_ext fun X => ?_
  rw [integral_map cx.measurable.aemeasurable (Pt.continuous_apply X).aestronglyMeasurable,
    integral_map cy.measurable.aemeasurable (Pt.continuous_apply X).aestronglyMeasurable]
  simp_rw [hx,hy]
  refine tendsto_nhds_unique (w.shrink _) ((v.shrink _).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [t.bill X hs.le]

omit [SlopeTensor R] [SlopeTensor S] [HavePointCore] in
private lemma sub {x : v.Eval → L.Pt} {y : w.Eval → L.Pt}
    (cx : Continuous x) (cy : Continuous y)
    (eqn : w.rawLaw.map y = v.rawLaw.map x) :
    range y ⊆ range x := by
  rintro _ ⟨e,rfl⟩
  by_contra no
  have c := (isCompact_range cx).isClosed.isOpen_compl
  have p := (c.preimage cy).measure_pos w.rawLaw ⟨e,no⟩
  rw [← Measure.map_apply cy.measurable c.measurableSet, eqn,
    Measure.map_apply cx.measurable c.measurableSet] at p
  simp at p


lemma Twin.visit [EvalPointKit S] (a : L.D.Structured)
    (t : Twin i j v w) {V x}
    (c : D.Visit i V v x) (h : Area.Funded i v) :
    ∃ y, D.Visit j V w y := by
  have k := t.funded h
  obtain ⟨g,m,_⟩ := k 1 2 one_pos one_lt_two
  let p := fun e : w.Eval => e.point.restrict j
  have hy : IsTangent _ p := isTangent_restrict j w
  have ng (e) : ¬ (p e).IsGeneric := by
    intro r
    have l := (Area.Backdrop.ofTMap _ j.rank_eq).slope_quot (e := e) (g := g)
      (m e) le_rfl one_pos
    change e.slope (j.c _) _ = _ at l
    rw [← hy, r, IsTorsion.rk_eq] at l
    exact g.pos.ne l
  let y := fun e => (⟨p e, ng e⟩ : L.Pt)
  have cy : Continuous y := Pt.embedding.isInducing.continuous_iff.mpr
    (hy.continuous fun e => a.maximal (y e))
  have law := t.law c.cont cy c.tangent hy
  have onto := Subset.antisymm (sub c.cont cy law) (sub cy c.cont law.symm)
  refine ⟨y, c.cell, by rw [t.weight,c.weight], cy, onto.trans c.onto, law.trans c.law,
    hy, ?_⟩
  have b : Area.Couple (TFun.id _) j i w v y x := by
    refine ⟨⟨AF.IsEquiv.id _,fun _ => rfl,fun _ => rfl⟩,k,h,t.weight.symm,cy,c.cont,onto,?_,?_,?_⟩
    · rw [mapOrZero_eq_map cy.aemeasurable, mapOrZero_eq_map c.cont.aemeasurable]
      rw [Place.rawLaw,Place.rawLaw,t.weight,
        Measure.map_smul _ c.cont.aemeasurable, Measure.map_smul _ cy.aemeasurable] at law
      have e := congrArg ((ENNReal.ofReal v.weight)⁻¹ • ·) law
      rwa [smul_smul,smul_smul, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr v.weight_pos).ne' ENNReal.ofReal_ne_top,
        one_smul,one_smul] at e
    · intro e f hef Y
      exact (c.tangent f Y).symm.trans (hef ▸ hy e Y)
    · intro e f hef Y s
      rw [← c.read,← c.read,hef]
  intro e X s
  obtain ⟨f,ef⟩ : y e ∈ range x := onto ▸ mem_range_self _
  rw [← ef,c.read]
  exact b.trace ef.symm X s

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
