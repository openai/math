module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Inspection.Verify
public import OAI.NumberTheory.Langlands.AG.TinyAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Scaffold
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Chisel
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! # Assembling looms -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Scaffold
open _root_.CategoryTheory AG Space Filter

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
  {B I : Type*} [LinearOrder I] {l : Lace X.special.gd B I}
  {a : X.Accent} {r : X.Ladder} (m : Scaffold l r a)

lemma price_nonneg (z b i) : 0 ≤ m.price z b i :=
  mul_nonneg (m.valid.valid b i).pos.le (nonneg ..)

lemma unit [Finite I] (z) : ∃ i, ∀ b, m.price z b i = 0 := by
  obtain ⟨p,e⟩ := m.clear.range.ge (center z)
  obtain ⟨i,hi⟩ := stratum m.valid p
  refine ⟨i,fun b => mul_eq_zero_of_right _ (free z ?_)⟩
  rw [m.hit_van,← e]
  rintro ⟨q,⟨_,bad⟩,eq⟩
  exact bad ((m.clear.closed.pt.injective eq).symm ▸ hi)

section
variable [ChartedAPI R.k]

lemma start : ∀ᶠ K in atTop, ∀ z, ∃ k, 1 ≤ K * X.testVal (m.near k) z := by
  have cov (x) (mem : x ∈ (timebar X).vanishing) :
      ∃ k ∈ Set.univ, x ∈ (m.near k).vanishing := by
    rw [vanishing_timebar,← m.clear.range] at mem
    obtain ⟨p,rfl⟩ := mem
    obtain ⟨k,hk⟩ := m.seeds p
    exact ⟨k,trivial,(m.van k).ge ⟨p,hk,rfl⟩⟩
  filter_upwards [covering m.clear.chart Set.finite_univ (fun k _ => m.vertical' k) cov 1]
    with K h z
  simpa only [one_mul,timebar_price,zero_lt_one,true_implies,Set.mem_univ,true_and] using h z

lemma step (k) (b) : ∀ᶠ K in atTop, ∀ z d, 0 < d →
    d ≤ X.testVal (m.near k) z → d ≤ m.price z b (m.idx k) →
    ∃ j, m.idx k < m.idx j ∧ r.step (m.root j) < r.step (m.root k) ∧
      d ≤ K * X.testVal (m.near j) z := by
  let W := m.near k ⊔ (m.hit b (m.idx k)).J
  let s := {j | m.idx k < m.idx j ∧ r.step (m.root j) < r.step (m.root k)}
  have cov (x) (hx : x ∈ W.vanishing) : ∃ j ∈ s, x ∈ (m.near j).vanishing := by
    rw [show W = _ from rfl,van_sup,m.van,m.hit_van] at hx
    obtain ⟨⟨p,h,rfl⟩,q,hq,e⟩ := hx
    obtain ⟨j,move,mem⟩ := m.beyond k _ h (m.clear.closed.pt.injective e ▸ hq)
    exact ⟨j,move,(m.van j).ge ⟨p,mem,rfl⟩⟩
  filter_upwards [covering m.clear.chart s.toFinite (fun j _ => m.vertical' j)
    cov (max 1 (rate l b (m.idx k)))] with K e z d pos deep low
  have lim : d ≤ max 1 (rate l b (m.idx k)) * X.testVal W z := by
    unfold W
    rcases sup_or (I := m.near k) (J := (m.hit b (m.idx k)).J) z with h|h
    · rw [h]
      exact deep.trans (le_mul_of_one_le_left (nonneg ..) (le_max_left ..))
    · rw [h]
      exact low.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (nonneg ..))
  obtain ⟨j,mv,bnd⟩ := e z (pos.trans_le lim)
  exact ⟨j,mv.1,mv.2,lim.trans bnd⟩

variable [Finite B] [Finite I]

lemma law : ∀ᶠ K in atTop, (m.loom K).toBean.Law := by
  have comp : ∀ᶠ K in atTop, ∀ b c i z, m.price z b i ≤ K * m.price z c i :=
    eventually_all.mpr fun b => eventually_all.mpr fun c => eventually_all.mpr fun i =>
      (m.vertical c i).bound m.clear.chart (by rw [m.hit_van,m.hit_van])
        _ (m.valid.valid c i).pos
  have skip : ∀ᶠ K in atTop, ∀ b k i, i < m.idx k →
      ∀ z, X.testVal (m.near k) z ≤ K * m.price z b i := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun k => eventually_all.mpr fun i =>
      eventually_all.mpr fun lt => ?_
    have sub : (m.near k).vanishing ⊆ (m.hit b i).J.vanishing := by
      rw [m.van,m.hit_van]
      exact Set.image_mono fun x hx =>
        ⟨m.valid.mono lt.le (m.hull _ hx),fun bad => bad.2 _ lt (m.hull _ hx)⟩
    simpa only [one_mul] using
      (m.vertical b i).bound m.clear.chart sub 1 (m.valid.valid b i).pos
  filter_upwards [comp,skip,m.start,eventually_ge_atTop 1,
    eventually_all.mpr fun k => eventually_all.mpr (m.step k)] with K co sk st big step
  refine ⟨big,m.price_nonneg,fun z b c i => co b c i z,m.unit, fun z => ?_,
    fun z b k i h => sk b k i h z,fun z b k d => step k b z d⟩
  obtain ⟨k,h⟩ := st z
  exact ⟨k,r.hi _,h⟩
omit [Finite I] in
lemma guard : ∀ᶠ K in atTop, ∀ b i, {z | (m.loom K).toBean.Guard z b i} ⊆ (m.hit b i).zone := by
  have step (b k) : ∀ᶠ K in atTop, ∀ z,
      K * m.price z b (m.idx k) < X.testVal (m.near k) z → z ∈ (m.hit b (m.idx k)).zone := by
    have v : Heft (m.hit b (m.idx k)).j :=
      ⟨(m.hit _ _).small.fg,(m.hit _ _).small.sub⟩
    have p := (m.valid.valid b (m.idx k)).pos
    filter_upwards [eventually_ge_atTop 0,
      v.bound m.clear.chart (m.frontier b k) 1 p] with K pk e z low
    change X.testVal (m.hit b (m.idx k)).J z < X.testVal (m.hit b (m.idx k)).j z
    apply lt_of_not_ge
    intro bad
    specialize e z
    rw [one_mul] at e
    exact low.not_ge (e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bad p.le) pk))
  filter_upwards [eventually_all.mpr fun b => eventually_all.mpr (step b)] with K e b i z hz
  obtain ⟨k,rfl,low⟩ := hz
  exact e b k z low

end

section
variable [Nonempty B]

lemma actual (k) (z : X.param.Touch) (y : X.space z.A.R)
    (deep : (m.near k).val y = ⊥)
    (same : ∀ b, (m.hit b (m.idx k)).J.val y = (m.hit b (m.idx k)).J.val z.x) :
    ∃ p : (X.special.space.red (l.band (m.idx k))).space z.A.R,
      (neck X _).app p = y ∧ point ((inc X _).app p) ⊥ ∈ l.stratum (m.idx k) ∧
        ∀ b, m.price z b (m.idx k) = (l.stamp b (m.idx k)).price z.A p := by
  let b := Classical.arbitrary B
  let h := m.hit b (m.idx k)
  let s := (m.near k).vanishing
  obtain ⟨g,eg⟩ := h.center.closedImm.exists_lift (reduced_red s) (X.space.red s).ι (by
    rw [range_red, neck, inc, ptMap_comp', Set.range_comp, range_red]
    exact (m.van k).le.trans (Set.image_mono (m.hull k)))
  let q : (X.space.red s).space z.A.R :=
    ⟨y,(mem_red_iff y).mpr fun p => deep.le.trans bot_le⟩
  let p := g.app q
  have ep : (neck X _).app p = y := congrArg (fun f => Space.Hom.app f q) eg
  refine ⟨p,ep,?_,?_⟩
  · by_contra bad
    have w : point y ⊥ ∈ (m.hit b (m.idx k)).J.vanishing := by
      rw [m.hit_van,← ep]
      refine ⟨_,⟨?_,bad⟩,rfl⟩
      exact (range_red _).le (Set.mem_range_self (point p ⊥))
    exact (m.vertical _ _).nz z ((same b).symm.trans (le_bot_iff.mp w))
  · intro c
    obtain ⟨f⟩ := QC.Line.Frame.nonempty (l.stamp c (m.idx k)).line.val p
    have ideal : (m.hit c (m.idx k)).J.val z.x = Ideal.span {f.coeff ((l.stamp c (m.idx k)).sec.eval p)} := by
      rw [← QIdeal.Stamp.val_ofSec, ← (m.hit c (m.idx k)).pull, ← same, ← ep]
      rfl
    have nz := (m.vertical c (m.idx k)).nz z
    rw [ideal,Ne,Ideal.span_singleton_eq_bot] at nz
    rw [price,testVal,ideal,z.A.vIdeal_span nz,(l.stamp c (m.idx k)).price_eq z.A p f]
variable [Inspection.VerifyAPI R.k] [Finite B]

lemma delivery (K : ℝ) (q : Inspection X.space) :
    ∃ D : ℝ, 0 < D ∧ (m.loom K).toBean.Exact l q D := by
  have each (k) : ∀ᶠ D in atTop, ∀ (z : X.param.Touch), IsAlgClosed z.A.K →
      ∀ (a : q.space z.A.R), q.over.app a = z.x →
      ∀ (d : ℝ), 0 < d → D * d ≤ X.testVal (m.near k) z →
        (∀ b, m.price z b (m.idx k) ≤ d) →
        (m.loom K).toBean.Stub l q z a (m.idx k) d := by
    obtain ⟨v,hv⟩ := (Set.finite_range (fun b => (rate l b (m.idx k))⁻¹)).bddAbove
    obtain ⟨w,pw⟩ := exists_gt (max 1 v)
    have one : 1 < w := (le_max_left ..).trans_lt pw
    obtain ⟨C,_,f⟩ := Inspection.VerifyAPI.replaceMany q (m.pure k).fg
      (Set.finite_range fun b => (m.hit b (m.idx k)).J) (by rintro _ ⟨b,rfl⟩; exact (m.vertical _ _).1)
    filter_upwards [eventually_ge_atTop (C * w)] with D g z hz a x d pd deep cheap
    have wd := le_mul_of_one_le_left pd.le one.le
    obtain ⟨a',⟨u,v⟩,t,s⟩ := f z.A hz a (w*d) (pd.trans_le wd) (by
      rw [x, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right g pd.le).trans deep)
    refine ⟨a',⟨fun i => (u i).imp_right (wd.trans ·),v⟩, m.actual k z _ t ?_⟩
    rw [x] at s
    intro b
    refine s _ (Set.mem_range_self b) ((m.vertical _ _).nz z) ?_
    exact lt_of_le_of_lt ((le_inv_mul_iff₀ (m.valid.valid b (m.idx k)).pos).mpr (cheap b))
      (mul_lt_mul_of_pos_right
        (((hv (Set.mem_range_self b)).trans (le_max_right ..)).trans_lt pw) pd)
  obtain ⟨D,f,p⟩ := ((eventually_all.mpr each).and (eventually_gt_atTop 0)).exists
  exact ⟨D,p,fun z hz a x d pd k => f k z hz a x d pd⟩

lemma works [ChartedAPI R.k] [StampAPI] [Finite I] :
    ∃ K, (m.loom K).Works l r a := by
  obtain ⟨K,v,g⟩ := (m.law.and m.guard).exists
  exact ⟨K, {
    toLaw := v
    exact := m.delivery K
    dimension := rfl
    rank _ := rfl
    signature := m.signature
    pure := m.pure
    center := m.van
    reach _ _ := rfl
    eval _ _ _ := rfl
    stampRate _ _ := rfl
    stampIdeal b i := (m.hit b i).pull
    stampVanish := m.hit_van
    etched b i := (m.hit b i).certified m.clear (m.valid.cls b i) (g b i)
  }⟩

end

public theorem weaving [ChartDimAPI R.k] [Inspection.VerifyAPI R.k] [TinyAPI R.k] [StampAPI] :
    LoomAPI S where
  weave c r _ ha := by
    intro B I _ _ _ _ _ v
    obtain ⟨m⟩ := generate c v r ha
    obtain ⟨K,h⟩ := m.works
    exact ⟨m.loom K,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat.Scaffold
