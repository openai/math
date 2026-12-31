module

public import OAI.NumberTheory.Langlands.Twig
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Spread

/-! Comparing wing numbers on the same raw fibre. -/

public section
namespace OAI.NumberTheory.Langlands.AG.ECy

open Space _root_.CategoryTheory Cup

variable {k : Type} [Field k] [ChartDimAPI k]
  [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]
  {X : Space k} (hx : Charted X) {d} (hd : DimLE X d)

include hx hd

lemma positive_surj {w : ECy X d} (hw : w.Positive) (hi : IrreducibleSpace X.Pt)
    (z : ECy X d) : ∃ r : ℚ, z = r • w ∧ (z.Effective → 0 ≤ r) := by
  by_cases h : ∃ p : X.Pt, HasDim p d
  · obtain ⟨p,hp⟩ := h
    refine ⟨coeff p z / coeff p w, ext_coeff hx hd fun y hy => ?_,
      fun hz => div_nonneg (hz p hp) (hw p hp).le⟩
    have := hx.t0
    have := hx.quasiSober
    have g (x : X.Pt) (h : HasDim x d) : genericPoint X.Pt = x := by
      have e : genericPoint X.Pt ≤ x := by
        rw [pt_le_iff,genericPoint_closure]
        trivial
      exact e.antisymm (Cup.top_min hd h e)
    obtain rfl := (g _ hp).symm.trans (g _ hy)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (hw _ hp).ne']
  exact ⟨0,ext_coeff hx hd fun p hp => (h ⟨p,hp⟩).elim,fun _ => le_rfl⟩

end OAI.NumberTheory.Langlands.AG.ECy
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [RiseAPI R] [Steam R.k]
  {S : Shape R} [S.BedAPI] [S.Canvas]
  {O : Layer S} [NeZero O.level] (ho : O.Valid)
  {X : Space R.k} {f : X ⟶ O.sp} (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)

include ho hx

lemma grove (hi : IrreducibleSpace X.Pt) (z : ECy X (S.overhead O.level))
    (x : X (baseAlg R.k)) :
    (∀ y, (f ≫ O.spBase).app x = (f ≫ O.spBase).app y →
      S.wingNumber (f ≫ O.spBase) z x = S.wingNumber (f ≫ O.spBase) z y) ∧
    (∀ b : Badge S (baseAlg R.k), b.low O.level = (f ≫ O.spBase).app x → z.Effective →
      0 ≤ (S.wingNumber (f ≫ O.spBase) z x : ℝ) / R.Haar.real b.stabilizer) := by
  have st := Shape.Stand.screen ho hx
  have t := st.closure_thin
  let j := ((S.atlas O.level).red (closure (Set.range (ptMap (f ≫ O.spBase))))).ι
  obtain ⟨a,e⟩ : ∃ a, a ≫ j = f ≫ O.spBase :=
    hx.charted.reduced.exists_red_lift _ subset_closure
  have ti := spread_irred t.closed.pt.isEmbedding.isInducing
    (by rw [range_red]; exact (st.eye hi).irred)
  have ma := twig ho hx t e
  obtain ⟨w,hw⟩ := ECyAPI.exists_profile t.charted t.dim (fun _ => 1)
  obtain ⟨r,rfl,h⟩ := ECy.positive_surj hx.charted hx.dim
    (ECy.pull_positive_steam t.charted hx.charted ma t.dim
      (z := w) (fun p hp => by rw [hw p hp]; norm_num)) hi z
  have tw := (Shape.Stand.raw t).whir
  have pull := (S.whirLaw _).pull tw hx.charted ma
  rw [e] at pull
  have qp := (PQPProper.of_closedImm t.charted (S.bed _).charted t.closed).rep.domain
    (Shape.Canvas.pqp _)
  constructor
  · intro y hy
    have ax : a.app x = a.app y := (Space.mono_iff_injective _).mp
      t.closed.mono _ (by rw [← comp_app,← comp_app,e]; exact hy)
    rw [← map_smul,pull,pull,ax]
  intro b hb hz
  have ww : (r • w).Effective := fun p hp => by
    rw [map_smul,smul_eq_mul,hw _ hp,mul_one]; exact h hz
  have hb' : b.low O.level = j.app (a.app x) := by rw [← comp_app,e,hb]
  have k : S.wingNumber j (r • w) (a.app x) = S.wingMoment j (a.app x) (r • w) := by
    have k := (S.whirLaw _).chart tw qp.chart (r • w) (a.app x)
    rw [Category.id_comp] at k
    exact k
  rw [← map_smul, pull,k,
      ← (S.weight _).formula t ti _ b hb']
  exact (S.weight _).valid.nonneg t ww

lemma gather_grove (z : ECy X (S.overhead O.level))
    (x : O.sp (baseAlg R.k)) :
    (∀ y, O.spBase.app x = O.spBase.app y →
      ∀ a, ptMap O.spAct.gd.src a = ratPt x → ptMap O.spAct.gd.tgt a = ratPt y →
      S.gather (f ≫ O.spBase) f z x = S.gather (f ≫ O.spBase) f z y) ∧
    (∀ b : Badge S (baseAlg R.k), b.low O.level = O.spBase.app x → z.Effective →
      0 ≤ (S.gather (f ≫ O.spBase) f z x : ℝ) / R.Haar.real b.stabilizer) := by
  have c := Cup.cart_restrict hx.charted ho.bed.fresh.toAiry hx.closed hx.stable
  have w := (Shape.Stand.screen ho hx).whir
  have fin := RatFin.of_comp w.fin
  have t (p) (hp : HasDim p (S.overhead O.level)) :
      Cup.Thin O.spAct.gd (S.overhead O.level) (Cup.Atom.inc p ≫ f) :=
    ⟨Cup.Atom.charted hx.charted p,Cup.Atom.dim hx.charted hx.dim p,
      (Cup.Atom.closed hx.charted p).comp hx.closed,
      ((Cup.Atom.cart hx.charted hx.dim (c.fresh ho.bed.fresh) hp).trans c).stable⟩
  let fee (p : X.Pt) := S.gather ((Cup.Atom.inc p ≫ f) ≫ O.spBase) (Cup.Atom.inc p ≫ f)
                         (ECy.part (Cup.Atom.inc p) z)
  have sum (x) : S.gather (f ≫ O.spBase) f z x =
      ∑ p ∈ Cup.Atom.tops X (S.overhead O.level), fee p x := by
    rw [← w.collected_apply fin, ← Cup.Atom.sum_parts hx.charted hx.dim z,map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ht := t p ((Cup.Atom.mem_tops hx.charted hx.dim).mp hp)
    have wh := (Shape.Stand.screen ho ht).whir
    rw [Category.assoc] at wh
    unfold fee
    rw [w.collected_apply fin,w.gather_push fin (.of_closedImm ht.charted hx.charted
      (Cup.Atom.closed hx.charted p)) wh,Category.assoc]
  constructor
  · intro y e a h h'
    rw [sum,sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    replace hp := (Cup.Atom.mem_tops hx.charted hx.dim).mp hp
    have ht := t p hp
    have stab := ht.stable a
    rw [h,h'] at stab
    unfold fee
    by_cases hit : ratPt x ∈ Set.range (ptMap (Cup.Atom.inc p ≫ f))
    · obtain ⟨u,rfl⟩ := ht.charted.exists_ratPt_lift ho.bed.charted hit
      obtain ⟨v,rfl⟩ := ht.charted.exists_ratPt_lift ho.bed.charted (stab.mp hit)
      rw [Shape.gather_mono ht.closed.mono,Shape.gather_mono ht.closed.mono]
      exact (grove ho ht (Cup.whole_red hx.charted hp).irred _ _).1 v e
    · rw [Shape.gather_miss,Shape.gather_miss]
      · rintro ⟨u,rfl⟩; exact hit (stab.mpr ⟨_,ptMap_ratPt ..⟩)
      · rintro ⟨u,rfl⟩; exact hit ⟨_,ptMap_ratPt ..⟩
  intro b e hz
  rw [sum,Rat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_nonneg fun p hp => ?_
  replace hp := (Cup.Atom.mem_tops hx.charted hx.dim).mp hp
  have ht := t p hp
  unfold fee
  rw [← div_eq_mul_inv]
  by_cases hit : x ∈ Set.range (Cup.Atom.inc p ≫ f).app
  · obtain ⟨u,rfl⟩ := hit
    rw [Shape.gather_mono ht.closed.mono]
    exact (grove ho ht (Cup.whole_red hx.charted hp).irred _ _).2 b e
      (hz.part hx.charted ht.charted (Cup.Atom.closed hx.charted p) hx.dim)
  rw [Shape.gather_miss hit,Rat.cast_zero,zero_div]



variable {D : Setting R}

lemma sample_nonneg (r : Reading D O) (b : Badge S (baseAlg R.k))
    {ν : D.Trace} (hν : D.Balanced ν)
    {z : ECy X (S.overhead O.level)} (hz : z.Effective) :
    0 ≤ ν (r.wingSample b f z) / R.Haar.real b.stabilizer := by
  rw [div_eq_inv_mul,← smul_eq_mul,← map_smul]
  apply hν.nonneg
  intro d
  rw [LocallyConstant.smul_apply,sample,smul_eq_mul,← div_eq_inv_mul]
  exact (gather_grove ho hx z _).2 b (r.spBase_lands b d).symm hz

lemma sample_invariant (r : Reading D O) (b : Badge S (baseAlg R.k))
    (z : ECy X (S.overhead O.level)) (d) (j : R.JAll) (hj : j ∈ b.stabilizer) :
    r.wingSample b f z (MulOpposite.op j • d) = r.wingSample b f z d := by
  obtain ⟨a,ha,e⟩ := hj
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  let u : O.spAct.gd.arr (baseAlg R.k) :=
    ⟨r.lands b d,Shape.Actor.lower le_top a,ha.lower _⟩
  rw [sample,sample]
  symm
  apply congrArg
  refine (gather_grove ho hx z _).1 _ (by rw [spBase_lands,spBase_lands]) (ratPt u)
    (ptMap_ratPt _ u) ?_
  rw [ptMap_ratPt]
  apply congrArg
  refine (r.reframe b.inspector d a ha).trans ?_
  rw [← Badge.act_inspector,← e,Badge.smul_inspector]
  exact r.shift _ d j

omit hx in
lemma Rated.orchardLaw {r : Reading D O} {ν μ} (d : r.Rated ν μ) :
    OrchardLaw r ν μ where
  valid := d.valid
  formula {_} _ {b} hb {_ _} hx e := by
    have w := (Shape.Stand.screen ho hx).whir
    refine ⟨fun i => r.sampleLin (b i) w,
      fun z => ⟨d.orchard hb hx ?_ z,
        fun i => sample_invariant ho hx r _ z,?_⟩⟩
    · rintro _ ⟨x,rfl⟩
      rw [ptMap_comp]
      exact e.le (Set.mem_range_self x)
    intro i d U u hu x h
    change r.wingSample _ _ _ d = _
    rw [sample, ← h, Shape.gather_mono hx.closed.mono,(S.whirLaw _).chart w hu]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
