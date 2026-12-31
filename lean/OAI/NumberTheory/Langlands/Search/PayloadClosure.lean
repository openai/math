module

public import OAI.NumberTheory.Langlands.Search.PayloadApi
import OAI.NumberTheory.Langlands.Grid.GridGen
import OAI.NumberTheory.Langlands.Grid.GridJoint

/-!
# The payload grid construction

Use cell events with arbitrary bounds as tests (cuts from cells clipped
to the frame). For a lattice term we must compute the rank of the value.
Thanks to the valuation laws, given exact ranks on generators, it's enough
to show that every term has rank *at least* the measure predicted.

Split the frame by the finitely many spatial boundaries in the term.
In a piece that sees no more boundaries, tests are a chain: the portion
of the term is a subcell whose cut is less than or equal to the value of
the term, by monotonicity. Count this mass by the rank law for cells.
This count remains valid when adding over pieces: at each split,
intersections with the value get injected disjointly into the
intersection on the parent. Thus the rank lower bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Payload

open MeasureTheory Set

variable {ι : Type}

namespace Cell

variable {F A C : Cell ι}

def lo (A : Cell ι) : Option ι → ℝ := fun i => Option.elim i A.x A.a
def hi (A : Cell ι) : Option ι → ℝ := fun i => Option.elim i A.x' A.b
def body (p : Pt ι) : Option ι → ℝ := fun i => Option.elim i p.1 p.2.2

def box (l r : Option ι → ℝ) (t : ℝ) : Cell ι :=
  ⟨l none, r none, t, l ∘ some, r ∘ some⟩

@[simp] lemma lo_box (l r : Option ι → ℝ) (t : ℝ) : (box l r t).lo = l := by
  funext i; cases i <;> rfl
@[simp] lemma hi_box (l r : Option ι → ℝ) (t : ℝ) : (box l r t).hi = r := by
  funext i; cases i <;> rfl
@[simp] lemma t_box (l r : Option ι → ℝ) (t : ℝ) : (box l r t).t = t := rfl

lemma valid_iff : A.Valid ↔ 0 ≤ A.t ∧ A.lo ≤ A.hi :=
  ⟨fun h => ⟨h.nonneg, by rintro (_|i); exact h.x_le; exact h.le i⟩,
   fun h => ⟨h.2 none, h.1, fun i => h.2 (some i)⟩⟩

lemma inside_iff :
    A.Inside C ↔ A.t ≤ C.t ∧ C.lo ≤ A.lo ∧ A.hi ≤ C.hi :=
  ⟨fun h => ⟨h.time, by rintro (_|i); exact h.left; exact h.lo i,
      by rintro (_|i); exact h.right; exact h.hi i⟩,
   fun h => ⟨h.2.1 none, h.2.2 none, h.1, fun i => h.2.1 (some i),
      fun i => h.2.2 (some i)⟩⟩

lemma Sub.trans (h : C.Sub A) (g : A.Sub F) : C.Sub F :=
  let ⟨a,b,c⟩ := inside_iff.mp h.2
  let ⟨d,e,f⟩ := inside_iff.mp g.2
  ⟨h.1, inside_iff.mpr ⟨a.trans d, e.trans b, c.trans f⟩⟩

lemma Valid.sub (h : A.Valid) : A.Sub A :=
  ⟨h, inside_iff.mpr ⟨le_rfl, le_rfl, le_rfl⟩⟩

lemma event_iff {p} :
    point p ∈ A.event ↔ p.2.1 ≤ A.t ∧ ∀ i, body p i ∈ Ioc (A.lo i) (A.hi i) := by
  simp [point_mem_event, jets, body, lo, hi, Option.forall, and_left_comm]

lemma region_iff {p} :
    p ∈ A.region ↔ p.2.1 ∈ Ioc 0 A.t ∧ ∀ i, body p i ∈ Ioc (A.lo i) (A.hi i) := by
  simp [region, jets, body, lo, hi, Option.forall, and_left_comm]

lemma Inside.region (h : A.Inside C) : A.region ⊆ C.region := by
  intro p hp
  obtain ⟨t,l,r⟩ := inside_iff.mp h
  obtain ⟨a,b⟩ := region_iff.mp hp
  exact region_iff.mpr ⟨⟨a.1,a.2.trans t⟩, fun i => Ioc_subset_Ioc (l i) (r i) (b i)⟩

def clip (F C : Cell ι) : Cell ι :=
  box (F.lo ⊔ ((C.lo ⊓ C.hi) ⊓ F.hi)) (F.lo ⊔ (C.hi ⊓ F.hi)) (max 0 (min C.t F.t))

lemma clip_sub (h : F.Valid) (C : Cell ι) : (F.clip C).Sub F := by
  obtain ⟨a,b⟩ := valid_iff.mp h
  simp [Sub, clip, valid_iff, inside_iff, a, b]
  exact le_sup_of_le_right (inf_le_inf_right _ inf_le_right)

lemma clip_id (h : C.Sub F) : F.clip C = C := by
  obtain ⟨a,b⟩ := valid_iff.mp h.1
  obtain ⟨t,l,r⟩ := inside_iff.mp h.2
  rw [clip, inf_eq_left.mpr b, inf_eq_left.mpr r, inf_eq_left.mpr (b.trans r),
    sup_eq_right.mpr l, sup_eq_right.mpr (l.trans b), min_eq_left t, max_eq_right a]
  rfl

lemma clip_region (F C : Cell ι) :
    (F.clip C).region = F.region ∩ point ⁻¹' C.event := by
  ext p
  rw [mem_inter_iff, mem_preimage, region_iff, region_iff, event_iff,
    and_and_and_comm (a := _ ∈ Ioc 0 F.t), ← forall_and]
  simp only [clip, t_box, lo_box, hi_box, Pi.sup_apply, Pi.inf_apply, mem_Ioc]
  refine and_congr ?_ (forall_congr' fun i => ?_) <;>
    simp only [le_max_iff, le_min_iff, max_lt_iff, min_lt_iff] <;>
    grind

lemma measurable_region [Fintype ι] : MeasurableSet A.region :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod A.measurableSet_jets)

lemma Valid.vol [Fintype ι] (h : A.Valid) :
    volume A.region = ENNReal.ofReal A.weight := by
  rw [region, jets, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    volume_pi_pi, Real.volume_Ioc, Real.volume_Ioc]
  simp_rw [Real.volume_Ioc]
  rw [weight, mul_assoc, ENNReal.ofReal_mul (sub_nonneg.mpr h.x_le),
    ENNReal.ofReal_mul h.nonneg, ENNReal.ofReal_prod_of_nonneg, sub_zero]
  exact fun i _ => sub_nonneg.mpr (h.le i)

lemma Valid.mass [Fintype ι] (h : A.Valid) :
    volume.real A.region = A.weight := by
  rw [Measure.real, h.vol, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.x_le) h.nonneg)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h.le i))

def trim (A : Cell ι) (t : ℝ) := { A with t }

lemma trim_sub (h : A.Valid) {t} (h0 : 0 ≤ t) (ht : t ≤ A.t) : (A.trim t).Sub A :=
  ⟨valid_iff.mpr ⟨h0,(valid_iff.mp h).2⟩, inside_iff.mpr ⟨ht,le_rfl,le_rfl⟩⟩

lemma Valid.finite [Fintype ι] (h : A.Valid) : volume A.region ≠ ⊤ := by
  rw [h.vol]
  exact ENNReal.ofReal_ne_top

/-- Extract a height: to prove `c * volume(E) ≤ r`, it suffices if
every horizontal trim through the age of a point in E costs at most r. -/
lemma Valid.bill [Fintype ι] (h : A.Valid) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    {E : Set (Pt ι)} (he : E ⊆ A.region)
    (bound : ∀ p ∈ E, c * (A.trim p.2.1).weight ≤ r) :
    c * volume.real E ≤ r := by
  by_contra! hlo
  obtain ⟨s, hrs, hse⟩ := exists_between hlo
  let f (t) := c * (A.trim t).weight
  have hf : Continuous f := by simp only [f, trim, weight]; fun_prop
  have h0 : f 0 ≤ s := by simpa [f,trim,weight] using (hr.trans hrs.le)
  have h1 : s ≤ f A.t := by
    change s ≤ c * A.weight
    rw [← h.mass]
    exact hse.le.trans (mul_le_mul_of_nonneg_left (measureReal_mono he h.finite) hc)
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc h.nonneg hf.continuousOn ⟨h0,h1⟩
  have hv := (trim_sub h ht.1 ht.2).1
  have bad : ¬ E ⊆ (A.trim t).region := by
    intro k
    apply hse.not_ge
    dsimp only [f]
    rw [← hv.mass]
    exact mul_le_mul_of_nonneg_left (measureReal_mono k hv.finite) hc
  obtain ⟨p,hp,hpt⟩ := not_subset.mp bad
  have hmono : Monotone f := by
    intro a b hab
    simp only [f, trim, weight]
    have h1 := sub_nonneg.mpr h.x_le
    have h2 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => sub_nonneg.mpr (h.le i))
    gcongr
  have : p.2.1 < t := lt_of_not_ge fun k =>
    hrs.not_ge ((hmono k).trans (bound p hp))
  obtain ⟨a,b⟩ := region_iff.mp (he hp)
  exact hpt (region_iff.mpr ⟨⟨a.1,this.le⟩,b⟩)

abbrev Wall (ι : Type) := Option ι × ℝ

def Side (A : Cell ι) (w : Wall ι) : Prop :=
  w.2 ≤ A.lo w.1 ∨ A.hi w.1 ≤ w.2

lemma Inside.side (h : C.Inside A) {w} (hs : A.Side w) : C.Side w :=
  hs.imp (fun k => k.trans ((inside_iff.mp h).2.1 _))
    (fun k => ((inside_iff.mp h).2.2 _).trans k)

lemma Valid.split (h : A.Valid) {w} (hs : ¬A.Side w) :
    ∃ B C : Cell ι, B.Sub A ∧ C.Sub A ∧ B.Side w ∧ C.Side w ∧
      B.hi w.1 ≤ C.lo w.1 ∧ A.region ⊆ B.region ∪ C.region := by
  classical
  rcases w with ⟨i,t⟩
  have ha : A.lo i ≤ t := (lt_of_not_ge (fun h => hs (.inl h))).le
  have hb : t ≤ A.hi i := (lt_of_not_ge (fun h => hs (.inr h))).le
  let l := Function.update A.lo i t
  let r := Function.update A.hi i t
  have lr : ∀ j, A.lo j ≤ l j ∧ l j ≤ r j ∧ r j ≤ A.hi j := by
    intro j
    by_cases e : j = i
    · simp [l,r,e,ha,hb]
    · simp [l,r,e,(valid_iff.mp h).2 j]
  have ll : A.lo ≤ l := fun j => (lr j).1
  have rr : r ≤ A.hi := fun j => (lr j).2.2
  have m : l ≤ r := fun j => (lr j).2.1
  refine ⟨box A.lo r A.t, box l A.hi A.t, ?_, ?_, .inr ?_, .inl ?_, ?_, ?_⟩
  · simp [Sub, valid_iff, inside_iff, h.nonneg, ll.trans m, rr]
  · simp [Sub, valid_iff, inside_iff, h.nonneg, m.trans rr, ll]
  · simp [r]
  · simp [l]
  · simp [r,l]
  · intro p hp
    obtain ⟨a,b⟩ := region_iff.mp hp
    simp only [mem_union, region_iff, t_box, lo_box, hi_box]
    rcases le_or_gt (body p i) t with k|k
    · refine .inl ⟨a, fun j => ⟨(b j).1, ?_⟩⟩
      by_cases e : j = i
      · simpa [e,r]
      · simpa [e,r] using (b j).2
    · refine .inr ⟨a, fun j => ⟨?_, (b j).2⟩⟩
      by_cases e : j = i
      · simpa [e,l]
      · simpa [e,l] using (b j).1

lemma walls [Fintype ι] (C : Cell ι) :
    ∃ ws : List (Wall ι), ∀ A : Cell ι, (∀ w ∈ ws, A.Side w) →
      ∀ p ∈ A.region ∩ C.region, (A.trim p.2.1).Inside C := by
  classical
  let l : List (Option ι) := Finset.univ.toList
  refine ⟨l.map (fun i => (i,C.lo i)) ++ l.map (fun i => (i,C.hi i)), ?_⟩
  rintro A hs p ⟨ha,hb⟩
  obtain ⟨a,b⟩ := region_iff.mp ha
  obtain ⟨u,v⟩ := region_iff.mp hb
  refine inside_iff.mpr ⟨u.2, fun i => ?_, fun i => ?_⟩
  · exact (hs (i,C.lo i) (by simp [l])).resolve_right ((v i).1.trans_le (b i).2).not_ge
  · exact (hs (i,C.hi i) (by simp [l])).resolve_left ((b i).1.trans_le (v i).2).not_ge

end Cell

open Cell

namespace Data

variable [Fintype ι] {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {F : Cell ι} {c : ℝ} {cut : Cell ι → L} (h : Data F c cut)
include h

lemma count (E : Set (Pt ι)) (X : L) (ws : List (Wall ι))
    {A : Cell ι} (ha : A.Sub F)
    (pay : ∀ B : Cell ι, B.Sub A → (∀ w ∈ ws, B.Side w) →
      ∀ p ∈ B.region ∩ E, cut (B.trim p.2.1) ≤ X) :
    c * volume.real (A.region ∩ E) ≤ rk (cut A ⊓ X) := by
  induction ws generalizing A with
  | nil =>
    refine ha.1.bill h.nonneg (rk_nonneg _) inter_subset_left ?_
    intro p hp
    obtain ⟨⟨a,b⟩,_⟩ := region_iff.mp hp.1
    have k := trim_sub ha.1 a.le b
    rw [← h.rank (k.trans ha)]
    exact rk_mono (le_inf (h.mono (k.trans ha) ha k.2) (pay A ha.1.sub (by simp) p hp))
  | cons w ws ih =>
    have pass (B : Cell ι) (hb : B.Sub A) (hs : B.Side w) :
        c * volume.real (B.region ∩ E) ≤ rk (cut B ⊓ X) := by
      refine ih (hb.trans ha) fun C hc hs' => pay C (hc.trans hb) ?_
      simpa using And.intro (hc.2.side hs) hs'
    by_cases hs : A.Side w
    · exact pass A ha.1.sub hs
    obtain ⟨B,C,hb,hc,s,t,d,cover⟩ := ha.1.split hs
    have h0 : (cut B ⊓ X) ⊓ (cut C ⊓ X) = ⊥ := by
      refine bot_unique ((inf_le_inf inf_le_left inf_le_left).trans
        (h.disj (hb.trans ha) (hc.trans ha) ?_).le)
      rcases w with ⟨_|i,r⟩
      · exact .inl d
      · exact .inr ⟨i,d⟩
    rw [Subset.antisymm cover (union_subset hb.2.region hc.2.region), union_inter_distrib_right]
    refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) h.nonneg).trans ?_
    rw [mul_add]
    refine (add_le_add (pass B hb s) (pass C hc t)).trans ?_
    rw [← rk_sup_add_rk_inf, h0, rk_bot, add_zero]
    exact rk_mono (sup_le (inf_le_inf_right X (h.mono (hb.trans ha) ha hb.2))
      (inf_le_inf_right X (h.mono (hc.trans ha) ha hc.2)))

omit [CutOK L] in
lemma residual : 0 ≤ rk (⊤ : L) - c * F.weight := by
  rw [← h.rank h.valid.sub]
  exact sub_nonneg.mpr (rk_mono le_top)

lemma total : (law F c (rk (⊤ : L))) univ = ENNReal.ofReal (rk (⊤ : L)) := by
  rw [law, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_point .univ, preimage_univ, Measure.restrict_apply_univ,
    h.valid.vol]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_mul h.nonneg, ← ENNReal.ofReal_add ?_ h.residual, add_sub_cancel]
  rw [← h.rank h.valid.sub]
  exact rk_nonneg _

omit h [CutOK L] in
lemma event_mass {e : Set (Ω ι)} (he : UpperEvent e) (hb : ⊥ ∉ e) (hc : 0 ≤ c) :
    (law F c (rk (⊤ : L))).real e = c * volume.real (F.region ∩ point ⁻¹' e) := by
  rw [Measure.real, law, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ he.meas, indicator_of_notMem hb, smul_zero, add_zero,
    Measure.map_apply measurable_point he.meas,
    Measure.restrict_apply (measurable_point he.meas), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, inter_comm]
  rfl

def Pays (F : Cell ι) (cut : Cell ι → L) (e : Set (Ω ι)) (X : L) : Prop :=
  (⊥ ∈ e → X = ⊤) ∧
  ∃ ws : List (Wall ι), ∀ A : Cell ι, A.Sub F → (∀ w ∈ ws, A.Side w) →
    ∀ p ∈ A.region, point p ∈ e → cut (A.trim p.2.1) ≤ X

variable {α : Type} (f : α → Cell ι)

omit [CutOK L] in
lemma pays (p : Grid.Expr α) :
    Pays F cut (p.eval (fun i => (f i).event)) (p.eval (fun i => cut (F.clip (f i)))) := by
  induction p with
  | top =>
    exact ⟨fun _ => rfl, [], fun _ _ _ _ _ _ => le_top⟩
  | bot =>
    exact ⟨fun h => h.elim, [], fun _ _ _ _ _ h => h.elim⟩
  | var i =>
    obtain ⟨ws,k⟩ := walls (F.clip (f i))
    refine ⟨fun he => ((f i).bot_notMem_event he).elim, ws, ?_⟩
    intro A ha hs q hq he
    obtain ⟨⟨a,b⟩,_⟩ := region_iff.mp hq
    refine h.mono ((trim_sub ha.1 a.le b).trans ha) (clip_sub h.valid _) (k A hs q ⟨hq,?_⟩)
    rw [clip_region]
    exact ⟨ha.2.region hq,he⟩
  | sup p q i j =>
    obtain ⟨bi,u,i⟩ := i
    obtain ⟨bj,v,j⟩ := j
    rw [Grid.Expr.eval, Grid.Expr.eval]
    refine ⟨?_, u ++ v, fun A ha hs r hr => ?_⟩
    · rintro (a|b)
      · rw [bi a, top_sup_eq]
      · rw [bj b, sup_top_eq]
    · rintro (a|b)
      · exact le_sup_of_le_left (i A ha (fun w hw => hs w (by simp [hw])) r hr a)
      · exact le_sup_of_le_right (j A ha (fun w hw => hs w (by simp [hw])) r hr b)
  | inf p q i j =>
    obtain ⟨bi,u,i⟩ := i
    obtain ⟨bj,v,j⟩ := j
    rw [Grid.Expr.eval, Grid.Expr.eval]
    refine ⟨?_, u ++ v, fun A ha hs r hr hab => ?_⟩
    · rintro ⟨a,b⟩
      rw [bi a, bj b, inf_top_eq]
    · exact le_inf (i A ha (fun w hw => hs w (by simp [hw])) r hr hab.1)
        (j A ha (fun w hw => hs w (by simp [hw])) r hr hab.2)

lemma upper {e X} (he : UpperEvent e) (hp : Pays F cut e X) :
    (law F c (rk (⊤ : L))).real e ≤ rk X := by
  by_cases hb : ⊥ ∈ e
  · have eu : e = univ := eq_univ_of_forall fun _ => he.upper bot_le hb
    rw [hp.1 hb, eu, Measure.real, h.total, ENNReal.toReal_ofReal (rk_nonneg _)]
  rw [event_mass he hb h.nonneg]
  obtain ⟨ws,k⟩ := hp.2
  refine (h.count _ X ws h.valid.sub ?_).trans (rk_mono inf_le_right)
  exact fun A ha hs p hab => k A ha hs p hab.1 hab.2

omit h in
open Topology Sum in
local instance : StandardBorelSpace (Ω ι) := by
  change StandardBorelSpace (Unit ⊕ Pt ι)
  have : BorelSpace (Unit ⊕ Pt ι) := by
    refine ⟨le_antisymm ?_ ?_⟩
    · intro s hs
      obtain ⟨a,b⟩ := measurableSet_sum_iff.mp hs
      have k : s = inl '' (inl ⁻¹' s) ∪ inr '' (inr ⁻¹' s) := by
        ext x
        cases x <;> simp [mem_image]
        exact ⟨fun k => ⟨_,k⟩, by rintro ⟨_,k⟩; exact k⟩
      borelize (Unit ⊕ Pt ι)
      rw [k]
      exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' a).union
        (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' b)
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨a,b⟩ := isOpen_sum_iff.mp hs
      exact measurableSet_sum_iff.mpr ⟨a.measurableSet,b.measurableSet⟩
  infer_instance

lemma tests [Countable α] (sep : ∀ x y : Ω ι, (∀ i, x ∈ (f i).event → y ∈ (f i).event) → x ≤ y) :
    ∃ G : Grid (Ω ι) L, G.law = law F c (rk (⊤ : L)) ∧
      ∀ i, G.cut (f i).event = cut (F.clip (f i)) := by
  let μ := law F c (rk (⊤ : L))
  have : IsFiniteMeasure μ := ⟨by rw [show μ univ = _ from h.total]; exact ENNReal.ofReal_lt_top⟩
  let e := fun i => (f i).event
  have he : ∀ i, UpperEvent (e i) := fun i => (f i).upperEvent
  let x := fun i => cut (F.clip (f i))
  have low (p : Grid.Expr α) : μ.real (p.eval e) ≤ rk (p.eval x) :=
    h.upper (p.upperEvent he) (h.pays f p)
  have step (p q : Grid.Expr α) (i : rk (p.eval x) = μ.real (p.eval e))
      (j : rk (q.eval x) = μ.real (q.eval e)) :
      rk ((p.sup q).eval x) = μ.real ((p.sup q).eval e) ∧
      rk ((p.inf q).eval x) = μ.real ((p.inf q).eval e) := by
    have sum : rk ((p.sup q).eval x) + rk ((p.inf q).eval x) =
        μ.real ((p.sup q).eval e) + μ.real ((p.inf q).eval e) := by
      simp only [Grid.Expr.eval, rk_sup_add_rk_inf, i, j]
      exact (measureReal_union_add_inter (q.upperEvent he).meas).symm
    exact (add_eq_add_iff_eq_and_eq (low _) (low _)).mp sum.symm |>.imp Eq.symm Eq.symm
  refine Grid.exists_of_tests (x := x) (μ := μ) he sep ?_
  intro p
  induction p with
  | sup p q i j => exact (step p q i j).1
  | inf p q i j => exact (step p q i j).2
  | top =>
    change rk (⊤ : L) = (law F c (rk (⊤ : L))).real univ
    rw [Measure.real, h.total, ENNReal.toReal_ofReal (rk_nonneg _)]
  | bot =>
    change rk (⊥ : L) = μ.real ∅
    rw [rk_bot, measureReal_empty]
  | var i =>
    change rk (cut (F.clip (f i))) = (law F c (rk (⊤ : L))).real (f i).event
    have hv := clip_sub h.valid (f i)
    rw [h.rank hv, event_mass (f i).upperEvent (f i).bot_notMem_event h.nonneg,
      ← clip_region, hv.1.mass]

abbrev RatBoxes (ι : Type) := (Option ι → ℚ) × (Option ι → ℚ) × ℚ

def test (z : RatBoxes ι) : Cell ι :=
  box (fun i => z.1 i) (fun i => z.2.1 i) z.2.2

omit h [Fintype ι] in
lemma sep (x y : Ω ι) (h : ∀ z : RatBoxes ι, x ∈ (test z).event → y ∈ (test z).event) :
    x ≤ y := by
  induction x using Payload.induction with
  | bot => exact bot_le
  | pt p =>
    have approx (ε : ℝ) (he : 0 < ε) :
        ∃ q : Pt ι, point q = y ∧ q.2.1 ≤ p.2.1 + ε ∧
          ∀ i, |body p i - body q i| ≤ ε := by
      choose a ha ka using fun t : ℝ => exists_rat_btwn (sub_lt_self t he)
      choose b hb kb using fun t : ℝ => exists_rat_btwn (lt_add_of_pos_right t he)
      let z : RatBoxes ι := (a ∘ body p, b ∘ body p, b p.2.1)
      have hp : point p ∈ (test z).event := by
        simp only [event_iff, test, t_box, lo_box, hi_box]
        exact ⟨(hb _).le, fun i => ⟨ka _,(hb _).le⟩⟩
      have hy := h z hp
      obtain ⟨q,_,hq⟩ := id hy
      rw [← hq, event_iff, test, t_box, lo_box, hi_box] at hy
      refine ⟨q, hq, hy.1.trans (kb _).le, fun i => ?_⟩
      have l := (ha (body p i)).trans (hy.2 i).1
      have u := (hy.2 i).2.trans_lt (kb (body p i))
      rw [abs_le]; constructor <;> linarith
    obtain ⟨q,rfl,_⟩ := approx 1 one_pos
    have near (ε : ℝ) (he : 0 < ε) : q.2.1 ≤ p.2.1 + ε ∧
        ∀ i, |body p i - body q i| ≤ ε := by
      obtain ⟨q',e,k⟩ := approx ε he
      cases (show q' = q from Sum.inr_injective e)
      exact k
    have e (i) : body p i = body q i := by
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      refine le_of_forall_pos_le_add fun ε he => ?_
      simpa using (near ε he).2 i
    exact point_le.mpr ⟨e none, le_of_forall_pos_le_add (fun ε he => (near ε he).1),
      funext (fun i => e (some i))⟩

lemma finish :
    ∃ G : Grid (Ω ι) L, G.law = law F c (rk (⊤ : L)) ∧
      ∀ C : Cell ι, C.Sub F → G.cut C.event = cut C := by
  obtain ⟨G,k,g⟩ := h.tests test sep
  refine ⟨G,k,fun C hc => ?_⟩
  obtain ⟨G',_,g'⟩ := h.tests (fun z => Option.elim z C test)
    (fun x y h => sep x y (fun i => h (some i)))
  have e : G = G' := Grid.ext_tests _ (fun i => (test i).upperEvent) sep
    (fun i => (g i).trans (g' (some i)).symm)
  rw [e]
  simpa [clip_id hc] using g' none

end Data
end OAI.NumberTheory.Langlands.Search.Payload

public theorem OAI.NumberTheory.Langlands.Search.payloadResults : Search.PayloadResults where
  exists_grid h := Search.Payload.Data.finish h
