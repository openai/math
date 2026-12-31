module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.Meter.IsTag.Tag
public import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Tagging by orbits

Tag all translates simultaneously by a regular label. Compatibility with
wire operations, and invariance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open MeasureTheory Filter _root_.Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}

theorem Sub.AttainClosed.of_lcyl {U : S.Sub} (h : U.AttainClosed)
    (hx : 0 < S.mass X) {p : S.pred Y} (hp : U.mem (S.ten.lcyl X p)) : U.mem p :=
  h (Sub.approx_of_cyl hx (by
    have := U.map (tBraid Y X).inv hp
    rwa [TensorPP.lcyl, S.map_inv_hom] at this))

namespace RightAct

variable {G : Type*} [Group G] [MeasurableSpace G] (a : S.RightAct G) (m : S.Label X G)

/-- A regular label for an action on the whole system. -/
structure Covariant : Prop where
  pos : 0 < S.mass X
  cell (g : G) (D : Set G) : a.act g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D)

variable [S.Independent]

/-- Tag of the orbit. -/
def orbitTag (p : S.pred Y) : S.pred (X ⊗ₒ Y) :=
  m.tag (S.pair X Y) (fun g => a.act g p)

@[simp] theorem orbitTag_of_fix {p : S.pred Y} (hp : (a.fix Set.univ).mem p) :
    a.orbitTag m p = S.ten.lcyl X p := by
  simp only [orbitTag, a.mem_fix.mp hp _ (Set.mem_univ _), Meter.tag_const]
  rfl

variable [S.Complete] [TopologicalSpace G] [BorelSpace G] [CompactSpace G]

omit [Group G] in
private theorem strong {α : Type*} [MetricSpace α] {f : G → α} (hf : Continuous f) :
    StronglyMeasurable f := by
  borelize α
  exact stronglyMeasurable_iff_measurable_separable.mpr
    ⟨hf.measurable, (isCompact_range hf).isSeparable⟩

namespace IsContinuous

variable {a m} (ha : a.IsContinuous)
include ha

variable (m)

theorem isTag (p : S.pred Y) :
    m.IsTag (S.pair X Y) (fun g => a.act g p) (a.orbitTag m p) :=
  m.isTag_tag _ (strong (ha p)).aestronglyMeasurable

theorem dist_orbitTag (p q : S.pred Y) :
    dist (a.orbitTag m p) (a.orbitTag m q) = S.mass X * dist p q := by
  rw [dist_eq_rdist, (ha.isTag m p).rdist_eq (ha.isTag m q)]
  simp only [← dist_eq_rdist, Emb.dist_app, integral_const, measureReal_def, Meter.measure_univ]
  rw [S.rk_bot, sub_zero, rk_top, ENNReal.toReal_ofReal (S.mass_nonneg X)]
  rfl

theorem orbitTag_sup (p q : S.pred Y) :
    a.orbitTag m (p ⊔ q) = a.orbitTag m p ⊔ a.orbitTag m q := by
  apply (ha.isTag ..).unique
  simp only [RawPP.Hom.app_sup]
  exact (ha.isTag m p).sup (ha.isTag m q)

theorem orbitTag_inf (p q : S.pred Y) :
    a.orbitTag m (p ⊓ q) = a.orbitTag m p ⊓ a.orbitTag m q := by
  apply (ha.isTag ..).unique
  simp only [RawPP.Hom.app_inf]
  exact (ha.isTag m p).inf (ha.isTag m q)

theorem orbitTag_map (f : Mor Y Z) (p : S.pred Y) :
    a.orbitTag m (S.map f p) = S.map (X ◁ₐ f) (a.orbitTag m p) := by
  apply (ha.isTag ..).unique
  simp only [RawPP.Hom.app_map]
  exact (ha.isTag m p).wire_map _

theorem orbitTag_pre (f : Mor Z Y) (p : S.pred Y) :
    a.orbitTag m (S.pre f p) = S.pre (X ◁ₐ f) (a.orbitTag m p) := by
  apply (ha.isTag ..).unique
  simp only [RawPP.Hom.app_pre]
  exact (ha.isTag m p).wire_pre _

theorem orbitTag_cyl (Z : C) (p : S.pred Y) :
    a.orbitTag m (S.ten.cyl Z p) = S.ten.cyl12 Z (a.orbitTag m p) := by
  apply (ha.isTag ..).unique
  simp only [Emb.app_cyl]
  exact (ha.isTag m p).wire_cyl _

variable {m}

theorem orbitTag_mem {U : S.Sub} (hm : U.HasLabel m)
    (hU : U.MetricClosed) (hs : a.Stable U) {p : S.pred Y} (hp : U.mem p) :
    U.mem (a.orbitTag m p) :=
  (ha.isTag m p).mem ⟨p,hp⟩ (Eventually.of_forall fun _ => hs _ hp)
    (hU _) U.bot (fun _ hb _ hc => U.sup hb hc)
    (fun _ _ _ hb => U.rect (hm _) hb)

theorem fixed [IsTopologicalGroup G] (hm : a.Covariant m) (p : S.pred Y) :
    (a.fix Set.univ).mem (a.orbitTag m p) := by
  rw [mem_fix]
  intro g _
  have read : m.Read ((a.act g).label m) (· * g⁻¹) := by
    refine ⟨(continuous_id.mul continuous_const).measurable, Meter.ext fun D h => ?_⟩
    rw [Meter.cell_map _ h]
    exact (hm.cell ..).symm
  have h := read.isTag ((ha.isTag m p).emb (a.act g))
  simp only [← act_mul_app, inv_mul_cancel_right] at h
  exact h.unique (ha.isTag m p)

variable (m)

/-- Subsystem where the orbit tag is in W. -/
def tagPre (W : S.Sub) : S.Sub where
  mem p := W.mem (a.orbitTag m p)
  bot := by intro Y; rw [orbitTag_of_fix _ _ (a.fix Set.univ).bot]; exact W.lcyl X W.bot
  top := by intro Y; rw [orbitTag_of_fix _ _ (a.fix Set.univ).top]; exact W.lcyl X W.top
  sup hp hq := by rw [ha.orbitTag_sup]; exact W.sup hp hq
  inf hp hq := by rw [ha.orbitTag_inf]; exact W.inf hp hq
  map f _ hp := by rw [ha.orbitTag_map]; exact W.map _ hp
  pre f _ hp := by rw [ha.orbitTag_pre]; exact W.pre _ hp
  cyl Z Y p hp := by rw [ha.orbitTag_cyl]; exact W.map _ (W.cyl Z hp)

theorem tagPre_attainClosed (hx : 0 < S.mass X) {W : S.Sub} (h : W.AttainClosed) :
    (ha.tagPre m W).AttainClosed := by
  intro Y p hp
  apply h
  intro ε he
  obtain ⟨Z,q,hz,hq,d⟩ := hp (ε / S.mass X) (div_pos he hx)
  refine ⟨Z, _, hz, W.map (tAssoc ..).inv (show W.mem (a.orbitTag m q) from hq), ?_⟩
  rw [← S.dist_map_hom (tAssoc ..), S.map_hom_inv]
  change dist (S.ten.cyl12 Z _) _ < _
  rw [← ha.orbitTag_cyl, ha.dist_orbitTag, mul_comm (S.mass X), ← lt_div_iff₀ hx,
      mul_div_right_comm]
  exact d


variable {m}

/-- Taking invariants commutes with adjoining invariant cuts, if starting
with a stable closed subsystem containing a regular label. -/
theorem fix_adjoin [IsTopologicalGroup G] (hm : a.Covariant m)
    {U V : S.Sub} (hl : U.HasLabel m) (hs : a.Stable U) (hU : U.MetricClosed)
    (hV : V ≤ a.fix Set.univ) :
    (a.fix Set.univ) ⊓ (U ⊔ V).attain =
      ((a.fix Set.univ) ⊓ U ⊔ V).attain := by
  apply le_antisymm
  · let W := ((a.fix Set.univ) ⊓ U ⊔ V).attain
    have hW : W.AttainClosed := Sub.attainClosed_attain _
    have h : U ⊔ V ≤ ha.tagPre m W := by
      refine sup_le (fun Y p hp => ?_) fun Y p hp => ?_
      · have : (a.fix Set.univ) ⊓ U ≤ W := le_sup_left.trans (Sub.le_attain _)
        exact this ⟨ha.fixed hm p, ha.orbitTag_mem hl hU hs hp⟩
      · have hvw : V ≤ W := le_sup_right.trans (Sub.le_attain _)
        change W.mem (a.orbitTag m p)
        rw [orbitTag_of_fix _ _ (hV hp)]
        exact W.lcyl _ (hvw hp)
    rintro Y p ⟨hf,hp⟩
    have hw : W.mem (a.orbitTag m p) :=
      Sub.attain_le h (ha.tagPre_attainClosed m hm.pos hW) hp
    rw [orbitTag_of_fix _ _ hf] at hw
    exact hW.of_lcyl hm.pos hw
  · exact le_inf (Sub.attain_le (sup_le inf_le_left hV) (a.attainClosed_fix _))
      (Sub.attain_mono (sup_le_sup_right inf_le_right V))

/-- Regular label and invariants together generate. -/
theorem regular_generate [IsTopologicalGroup G] (hm : a.Covariant m)
    {U : S.Sub} (hl : U.HasLabel m) (hU : U.AttainClosed)
    (hf : a.fix Set.univ ≤ U) :
    U = ⊤ := by
  classical
  refine top_unique ?_
  intro Y p _
  apply hU.of_lcyl hm.pos
  have cell (s) : U.mem ((m.onLeft (S.pair X Y)).cell s) := U.cyl Y (hl s)
  obtain ⟨f,ht⟩ := strong ((ha p).comp continuous_inv)
  have step (F : SimpleFunc G (S.pred Y)) :
      ∃ q, U.mem q ∧ m.IsTag (S.pair X Y) (fun g => a.act g (F g)) q := by
    induction F using SimpleFunc.induction' with
    | const r => exact ⟨_, hf (ha.fixed hm r), ha.isTag m r⟩
    | @pcw F H s hs ihF ihH =>
      obtain ⟨_,hx,h1⟩ := ihF
      obtain ⟨_,hy,h2⟩ := ihH
      exact ⟨_, U.sup (U.inf hx (cell s)) (U.inf hy (cell sᶜ)),
        (h1.piecewise h2 hs).congr (.of_forall fun g => by by_cases g ∈ s <;> simp [*])⟩
  choose q hq htq using fun i => step (f i)
  apply (hU.metricClosed _).mem_of_tendsto _ (show ∀ᶠ i in atTop, U.mem (q i) from .of_forall hq)
  apply (m.isTag_const (S.pair X Y) p).tendsto htq
  exact .of_forall fun g => by
    have he := isometry_iff_dist_eq.mpr ((a.act g).dist_app (X := Y))
    simpa only [Function.comp_apply, act_act_inv] using!
      (he.continuous.tendsto _).comp (ht g)

end IsContinuous
end RightAct

namespace SubRightAct

variable {G : Type*} [Group G] [MeasurableSpace G] {a : S.SubRightAct G}
  {m : S.Label X G}

theorem regularLabel_iff (m : a.sub.sys.Label X G) :
    a.RegularLabel (a.sub.incl.label m) ↔ a.action.Covariant m := by
  constructor
  · intro h
    refine ⟨h.pos, fun g D => a.sub.incl.injective ?_⟩
    rw [← eval_incl]
    exact h.eval_cell g D
  · intro h
    refine ⟨h.pos, Sub.hasLabel_incl m, fun g D => ?_⟩
    change a.eval g (a.sub.incl (m.cell D)) = _
    rw [eval_incl, h.cell]
    rfl

/-- Regular label and invariants together generate. -/
theorem RegularLabel.generate [S.Independent] [a.sub.sys.Complete]
    [TopologicalSpace G] [BorelSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (hm : a.RegularLabel m) (ha : a.IsContinuous)
    {U : S.Sub} (hl : U.HasLabel m) (hU : U.AttainClosed) (hf : a.fix Set.univ ≤ U) :
    a.sub ≤ U := by
  obtain ⟨m,rfl⟩ := hm.hasLabel.exists_lift
  have h : a.sub.incl.comap U = ⊤ :=
    RightAct.IsContinuous.regular_generate ha ((regularLabel_iff m).mp hm) hl
      (a.sub.incl.attainClosed_comap hU) (fun _ p hp => hf ⟨p,hp,rfl⟩)
  intro Y p hp
  change (a.sub.incl.comap U).mem ⟨p,hp⟩
  rw [h]
  trivial

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
