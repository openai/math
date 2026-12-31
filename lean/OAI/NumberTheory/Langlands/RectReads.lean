module

public import OAI.NumberTheory.Langlands.RectReader
import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Rectangular reading: rank and lattice operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RectReader

open Filter MeasureTheory
open scoped Classical

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {X : Type*} {Y : Type*} [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y]
  [CutOK X] [CutOK Y]

variable (R : RectReader Ω X Y)

section

/- Key finite case: the rectangle events encode a pattern in
a finite poset, and we read an increasing function of the pattern.
Read supported on an upper subset to induct. -/
variable {ι : Type*} [PartialOrder ι]

omit [CutOK X] in
private theorem code (p : Ω → ι)
    (hp : ∀ i, UpperEvent {ω | i ≤ p ω})
    (x : ι → X) (hx : Monotone x)
    (s : Finset ι) (hs : IsUpperSet (s : Set ι)) :
    Integrable (fun ω => if p ω ∈ s then rk (x (p ω)) else 0) R.law ∧
    rk (s.sup (fun i => R.rect (x i) {ω | i ≤ p ω})) =
      ∫ ω, if p ω ∈ s then rk (x (p ω)) else 0 ∂R.law := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain rfl | hs' := s.eq_empty_or_nonempty
    · simp
    obtain ⟨i, hi, hmin⟩ := s.exists_minimal hs'
    let t := s.erase i
    have ht : IsUpperSet (t : Set ι) := by
      intro j k hjk hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hne (hjk.antisymm (hmin hj' hjk)), hs hjk hj'⟩

    obtain ⟨hgi,hgr⟩ := ih t (Finset.erase_ssubset hi) ht
    let E := {ω | p ω ∈ t}
    have hE : UpperEvent E := by
      have eq : E = ⋃ j ∈ t, {ω | j ≤ p ω} := by
        ext ω
        simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun h => ⟨_, h, le_rfl⟩, fun ⟨_,hj,h⟩ => ht h hj⟩
      rw [eq]
      exact .biUnion_finset hp _
    let z j := R.rect (x j) {ω | j ≤ p ω}
    let A := {ω | i ≤ p ω}
    have infEq : z i ⊓ t.sup z = R.rect (x i) (A ∩ E) := by
      apply le_antisymm
      · have h : t.sup z ≤ R.rect ⊤ E := by
          apply Finset.sup_le
          exact fun j hj => R.rect_mono le_top (hp j) hE (fun _ h => ht h hj)
        exact (inf_le_inf le_rfl h).trans (by
          unfold z
          rw [R.rect_inf_rect _ _ (hp i) hE, inf_top_eq])
      refine le_inf (R.rect_mono le_rfl ((hp i).inter hE) (hp i) Set.inter_subset_left) ?_
      have eq : A ∩ E = ⋃ j ∈ t.filter (i ≤ ·), {ω | j ≤ p ω} := by
        ext ω
        simp only [A,E, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_filter,
          Set.mem_ofPred_eq, exists_prop]
        exact ⟨fun ⟨a,b⟩ => ⟨_, ⟨b,a⟩, le_rfl⟩,
          fun ⟨_,⟨b,a⟩,h⟩ => ⟨le_trans a h, ht h b⟩⟩
      rw [eq, R.rect_biUnion_finset _ _ hp]
      apply Finset.sup_le
      intro j hj
      obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
      exact (R.rect_mono (hx hij) (hp j) (hp j) le_rfl).trans (Finset.le_sup (f:=z) hj)
    have hdiff : A \ E = {ω | p ω = i} := by
      ext ω
      simp only [A,E,t, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_erase]
      exact ⟨fun ⟨h,h'⟩ => by_contra fun ne => h' ⟨ne,hs h hi⟩, by rintro rfl; simp⟩
    have hfun : (fun ω => if p ω ∈ s then rk (x (p ω)) else 0) =
        fun ω => (if p ω ∈ t then rk (x (p ω)) else 0) +
          (A \ E).indicator (fun _ => rk (x i)) ω := by
      rw [hdiff]
      funext ω
      by_cases h : p ω = i <;> simp [t, h, hi]
    have meas := (hp i).meas.diff hE.meas
    rw [hfun, integral_add hgi ((integrable_const _).indicator meas)]
    refine ⟨hgi.add ((integrable_const _).indicator meas), ?_⟩
    change rk (s.sup z) = _
    rw [← hgr, integral_indicator meas, setIntegral_const, smul_eq_mul]
    have add := rk_sup_add_rk_inf (z i) (t.sup z)
    rw [infEq, R.rk_rect _ ((hp i).inter hE)] at add
    have sin : s = insert i t := (Finset.insert_erase hi).symm
    rw [sin, Finset.sup_insert]
    linear_combination add + R.rk_rect (x i) (hp i) -
      rk (x i) * measureReal_sdiff_add_inter (s:=A) (μ:=R.law) hE.meas

end

theorem _root_.OAI.NumberTheory.Langlands.UpperEvent.all_finset {ι : Type*} (s : Finset ι) {E : ι → Set Ω}
    (h : ∀ i, UpperEvent (E i)) : UpperEvent {ω | ∀ i ∈ s, ω ∈ E i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    simp only [Finset.forall_mem_insert, Set.ofPred_and]
    exact (h i).inter ih

private theorem finite_code {ι : Type*} [Fintype ι] (x : ι → X) (E : ι → Set Ω)
    (h : ∀ i, UpperEvent (E i)) :
    Integrable (fun ω => rk (⨆ i, ⨆ _ : ω ∈ E i, x i)) R.law ∧
    rk (⨆ i, R.rect (x i) (E i)) =
      ∫ ω, rk (⨆ i, ⨆ _ : ω ∈ E i, x i) ∂R.law := by
  let p ω : Finset ι := Finset.univ.filter (fun i => ω ∈ E i)
  have eq (s : Finset ι) (ω) : s ≤ p ω ↔ ∀ i ∈ s, ω ∈ E i := by
    simp [p, Finset.subset_iff]
  have hp (s) : UpperEvent {ω | s ≤ p ω} := by
    simp only [eq]
    exact UpperEvent.all_finset _ h

  have feq (ω) : (⨆ i, ⨆ _ : ω ∈ E i, x i) = (p ω).sup x := by
    simp [p, Finset.sup_eq_iSup]
  have zEq : (⨆ i, R.rect (x i) (E i)) =
      Finset.univ.sup fun s : Finset ι => R.rect (s.sup x) {ω | s ≤ p ω} := by
    apply le_antisymm
    · refine iSup_le fun i => Finset.le_sup_of_le (Finset.mem_univ ({i} : Finset ι)) ?_
      simp [eq]
    · refine Finset.sup_le fun s _ => ?_
      rw [R.finset_sup_rect _ _ (hp s)]
      refine Finset.sup_le fun i hi => le_iSup_of_le i ?_
      exact R.rect_mono le_rfl (hp s) (h i) (fun _ a => (eq ..).mp a i hi)
  simp only [zEq, feq]
  simpa only [Finset.mem_univ, ↓reduceIte] using
    R.code p hp (fun s => s.sup x) (fun _ _ h => Finset.sup_mono h) Finset.univ (by intro _ _ _ _; simp)


open scoped RankMetric Topology

variable {R} {f g : Ω → X} {y z : Y}

private theorem partial_lim [MetricSpace X] [RankMetric X] (x : ℕ → X) :
    Tendsto (fun n => ⨆ i : Fin n, x i) atTop (𝓝 (⨆ i, x i)) := by
  have h : Monotone (fun n => ⨆ i : Fin n, x i) := fun _ _ h => iSup_le fun i =>
    le_iSup_of_le (Fin.castLE h i) le_rfl
  have eq : (⨆ n, ⨆ i : Fin n, x i) = ⨆ i, x i :=
    le_antisymm (iSup_le fun _ => iSup_le fun _ => le_iSup x _)
      (iSup_le fun i => le_iSup_of_le (i+1) (le_iSup_of_le ⟨i,by omega⟩ le_rfl))
  rw [← eq]
  exact tendsto_atTop_iSup h

private theorem integral_reads (hf : R.Reads f y) :
    Integrable (fun ω => rk (f ω)) R.law ∧ rk y = ∫ ω, rk (f ω) ∂R.law := by
  let := Ranked.metricSpace X
  let := Ranked.metricSpace Y
  obtain ⟨x,E,hE,hf,rfl⟩ := hf
  let F n ω := rk (⨆ i : Fin n, ⨆ _ : ω ∈ E i, x i)
  have A n := R.finite_code (fun i : Fin n => x i) (fun i => E i) (fun i => hE i)

  have hm n : AEStronglyMeasurable (F n) R.law := (A n).1.aestronglyMeasurable
  have t : ∀ᵐ ω ∂R.law, Tendsto (fun n => F n ω) atTop (𝓝 (rk (f ω))) := by
    filter_upwards [hf] with ω hω
    rw [hω]
    exact (continuous_rk.tendsto _).comp (partial_lim (fun i => ⨆ _ : ω ∈ E i, x i))
  have b (a : X) : ‖rk a‖ ≤ rk (⊤ : X) := by
    rw [Real.norm_of_nonneg (rk_nonneg _)]
    exact rk_mono le_top
  constructor
  · exact (integrable_const _).mono'
      (aestronglyMeasurable_of_tendsto_ae _ hm t) (.of_forall (fun _ => b _))
  refine tendsto_nhds_unique ?_ (tendsto_integral_of_dominated_convergence _ hm
    (integrable_const _) (fun _ => .of_forall (fun _ => b _)) t)
  exact ((continuous_rk.tendsto _).comp
    (partial_lim (fun i => R.rect (x i) (E i)))).congr (fun n => (A n).2)

theorem Reads.integrable (hf : R.Reads f y) :
    Integrable (fun ω => rk (f ω)) R.law := (integral_reads hf).1

theorem Reads.rk_eq (hf : R.Reads f y) : rk y = ∫ ω, rk (f ω) ∂R.law :=
  (integral_reads hf).2


theorem Reads.le_iff (hf : R.Reads f y) (hg : R.Reads g z) :
    y ≤ z ↔ (∀ᵐ ω ∂R.law, f ω ≤ g ω) := by
  have h : y ≤ z ↔ rk (y ⊔ z) - rk z = 0 :=
    ⟨fun h => by rw [sup_eq_right.mpr h, sub_self], fun h =>
      sup_eq_right.mp (eq_of_le_of_rk_ge le_sup_right (sub_eq_zero.mp h).le).symm⟩
  have hi := (hf.sup hg).integrable
  rw [h, (hf.sup hg).rk_eq, hg.rk_eq, ← integral_sub hi hg.integrable]
  rw [integral_eq_zero_iff_of_nonneg_ae
    (.of_forall (fun _ => sub_nonneg.mpr (rk_mono le_sup_right)))
    (hi.sub hg.integrable)]
  refine eventually_congr (.of_forall fun ω => ?_)
  rw [Pi.zero_apply, sub_eq_zero]
  exact ⟨fun h => sup_eq_right.mp (eq_of_le_of_rk_ge le_sup_right h.le).symm,
    fun h => congrArg rk (sup_eq_right.mpr h)⟩

theorem Reads.unique (hf : R.Reads f y) (hf' : R.Reads f z) : y = z :=
  le_antisymm ((hf.le_iff hf').mpr (.of_forall (fun _ => le_rfl))) ((hf'.le_iff hf).mpr (.of_forall (fun _ => le_rfl)))

omit [CutOK X] in
/-- Existence by countable lower bounds dense from below. -/
theorem exists_reads {ι : Type*} [Countable ι]
    (x : ι → X) (E : ι → Set Ω) (h : ∀ i, UpperEvent (E i))
    (hf : ∀ᵐ ω ∂R.law, f ω = ⨆ i, ⨆ _ : ω ∈ E i, x i) : ∃ y, R.Reads f y :=
  ⟨_, reads_of_countable x E h hf rfl⟩

omit [Preorder Ω] [MeasurableSpace Ω] in
private theorem lower_approx [MetricSpace X] [RankMetric X]
    {x : ℕ → X} {E : ℕ → Set Ω} {ω : Ω} {a}
    (h : a = ⨆ i, ⨆ _ : ω ∈ E i, x i) :
    ∃ u : ℕ → Finset ℕ, (∀ n, ∀ i ∈ u n, ω ∈ E i) ∧
      Tendsto (fun n => (u n).sup x) atTop (𝓝 a) := by
  let u n := (Finset.range n).filter (fun i => ω ∈ E i)
  refine ⟨u, fun n i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  have e (n) : (u n).sup x = ⨆ i : Fin n, ⨆ _ : ω ∈ E i, x i := by
    simp [u, Finset.sup_eq_iSup]
    exact le_antisymm
      (iSup₂_le fun i h => le_iSup₂_of_le ⟨i,h.1⟩ h.2 le_rfl)
      (iSup₂_le fun i h => le_iSup₂_of_le i.1 ⟨i.2,h⟩ le_rfl)
  simp only [e, h]
  exact partial_lim (fun i => ⨆ _ : ω ∈ E i, x i)

theorem Reads.exists_binary [MetricSpace X] [RankMetric X]
    (hf : R.Reads f y) (hg : R.Reads g z)
    (q : X × X → X) (hq : Monotone q) (hc : Continuous q) :
    ∃ b, R.Reads (fun ω => q (f ω, g ω)) b := by
  obtain ⟨x,E,hE,hf,-⟩ := hf
  obtain ⟨x',E',hE',hg,-⟩ := hg
  refine exists_reads
    (fun t : Finset ℕ × Finset ℕ => q (t.1.sup x, t.2.sup x'))
    (fun t => {ω | ∀ i ∈ t.1, ω ∈ E i} ∩ {ω | ∀ i ∈ t.2, ω ∈ E' i})
    (fun _ => (.inter (.all_finset _ hE) (.all_finset _ hE'))) ?_
  filter_upwards [hf,hg] with ω h₁ h₂
  apply le_antisymm
  · obtain ⟨s,hs,h₁⟩ := lower_approx h₁
    obtain ⟨t,ht,h₂⟩ := lower_approx h₂
    exact le_of_tendsto ((hc.tendsto _).comp (h₁.prodMk_nhds h₂)) (.of_forall fun n =>
      le_iSup₂_of_le (s n, t n) ⟨hs n,ht n⟩ le_rfl)
  · rw [h₁,h₂]
    exact iSup₂_le fun _ h => hq
      ⟨Finset.sup_le fun i hi => le_iSup₂_of_le i (h.1 i hi) le_rfl,
        Finset.sup_le fun i hi => le_iSup₂_of_le i (h.2 i hi) le_rfl⟩

theorem Reads.inf (hf : R.Reads f y) (hg : R.Reads g z) :
    R.Reads (fun ω => f ω ⊓ g ω) (y ⊓ z) := by
  let := Ranked.metricSpace X
  obtain ⟨b,hb⟩ : ∃ b, R.Reads (fun ω => f ω ⊓ g ω) b :=
    hf.exists_binary hg (fun x => x.1 ⊓ x.2) (fun _ _ h => inf_le_inf h.1 h.2)
      (continuous_fst.inf continuous_snd)
  have le : b ≤ y ⊓ z :=
    le_inf ((hb.le_iff hf).mpr (.of_forall fun _ => inf_le_left))
      ((hb.le_iff hg).mpr (.of_forall fun _ => inf_le_right))
  have eq : rk b = rk (y ⊓ z) := by
    apply add_left_cancel (a := rk (y ⊔ z))
    rw [rk_sup_add_rk_inf, (hf.sup hg).rk_eq, hb.rk_eq, hf.rk_eq, hg.rk_eq,
      ← integral_add (hf.sup hg).integrable hb.integrable,
      ← integral_add hf.integrable hg.integrable]
    simp only [rk_sup_add_rk_inf]
  exact eq_of_le_of_rk_ge le eq.ge ▸ hb


/-- Slits indexed by an arbitrary real score. -/
theorem reads_slit (R : RectReader Ω X Y)
    {score : Ω → ℝ} (hm : Measurable score) (ho : Monotone score)
    {x : ℝ → X} (hx : Monotone x) :
    R.Reads (fun ω => x (score ω)) (⨆ t : ℝ, R.rect (x t) {ω | t ≤ score ω}) := by
  let E t : Set Ω := {ω | t ≤ score ω}
  have he (t) : UpperEvent (E t) := ⟨measurableSet_le measurable_const hm,
    fun _ _ h h' => le_trans h' (ho h)⟩
  let s := Set.range (fun q : ℚ => (q:ℝ)) ∪
    Set.range (fun q : ℚ => sInf {t | (q:ℝ) < rk (x t)})
  have : Countable s := (Set.Countable.union (Set.countable_range _)
    (Set.countable_range _)).to_subtype
  have hv (z : ℝ) : (⨆ t : s, ⨆ _ : (t:ℝ) ≤ z, x t) = x z := by
    refine eq_of_le_of_rk_ge (iSup₂_le fun t h => hx h) ?_
    by_contra! hz
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hz
    have no {t} (h : t ∈ s) (l : t ≤ z) : rk (x t) < (q:ℝ) :=
      lt_of_le_of_lt (rk_mono (le_iSup₂_of_le ⟨t,h⟩ l le_rfl)) h₁

    have least : IsLeast {t | (q:ℝ) < rk (x t)} z := by
      refine ⟨h₂, fun t h => le_of_not_gt (fun e => ?_)⟩
      obtain ⟨r,hr,hz'⟩ := exists_rat_btwn e
      exact (no (.inl ⟨r,rfl⟩) hz'.le).not_ge ((show (q:ℝ) < _ from h).le.trans
        (rk_mono (hx hr.le)))
    exact (no (.inr ⟨q,least.csInf_eq⟩) le_rfl).not_ge h₂.le
  have r : R.Reads (fun ω => x (score ω)) (⨆ t : s, R.rect (x t) (E t)) :=
    reads_of_countable (fun t => x (t : s)) _ (fun _ => he _)
      (.of_forall fun _ => (hv _).symm) rfl
  suffices (⨆ t : ℝ, R.rect (x t) (E t)) = ⨆ t : s, R.rect (x t) (E t) from
    this.symm ▸ r
  exact le_antisymm (iSup_le fun t => ((R.reads_rect (x t) (he t)).le_iff r).mpr
    (.of_forall fun _ => iSup_le fun h => hx h)) (iSup_le fun _ => le_iSup (fun t =>
      R.rect (x t) (E t)) _)


/-- Migration through a scaled specialization. The maps need not
preserve lattice operations, only respect rectangles. -/
theorem Reads.map {X' : Type*} {Y' : Type*} [CompleteLattice X'] [Ranked X'] [CutOK X']
    [CompleteLattice Y'] [Ranked Y'] [CutOK Y']
    (hf : R.Reads f y) (R' : RectReader Ω X' Y') (a : X → X') (b : Y → Y')
    (k : ℝ) (ha : Monotone a) (hb : Monotone b) (hl : R'.law = R.law)
    (ra : ∀ x, rk (a x) = k * rk x)
    (rb : ∀ y, rk (b y) = k * rk y)
    (hrect : ∀ x {s}, UpperEvent s → R'.rect (a x) s ≤ b (R.rect x s)) :
    R'.Reads (fun ω => a (f ω)) (b y) := by
  obtain ⟨x,E,hE,he,-⟩ := id hf
  let x' (s : Finset ℕ) := a (s.sup x)
  let E' (s : Finset ℕ) : Set Ω := {ω | ∀ i ∈ s, ω ∈ E i}
  have hE' s : UpperEvent (E' s) := .all_finset _ hE
  have aux (ω) (h : f ω = ⨆ i, ⨆ _ : ω ∈ E i, x i)
      {s} (hs : ω ∈ E' s) : s.sup x ≤ f ω := by
    rw [h]
    exact Finset.sup_le fun i hi => le_iSup₂_of_le i (hs i hi) le_rfl

  let z := ⨆ s, R'.rect (x' s) (E' s)
  have hz : R'.Reads (fun ω => a (f ω)) z := by
    refine reads_of_countable x' E' hE' ?_ rfl
    rw [hl]
    filter_upwards [he] with ω h
    symm
    refine eq_of_le_of_rk_ge (iSup₂_le fun s hs => ha (aux ω h hs)) ?_
    let := Ranked.metricSpace X
    obtain ⟨u,hu,t⟩ := lower_approx h
    rw [ra]
    refine le_of_tendsto (((continuous_rk.tendsto _).comp t).const_mul k)
      (.of_forall fun n => ?_)
    change k * rk ((u n).sup x) ≤ _
    rw [← ra]
    exact rk_mono (le_iSup₂_of_le (u n) (hu n) le_rfl)
  have eq : z = b y := by
    refine eq_of_le_of_rk_ge (iSup_le fun s =>
      (hrect _ (hE' s)).trans (hb (((R.reads_rect _ (hE' s)).le_iff hf).mpr
        (he.mono fun ω h => iSup_le (aux ω h))))) ?_
    rw [hz.rk_eq, rb, hf.rk_eq, hl, ← integral_const_mul]
    simp_rw [ra]
    exact le_rfl
  exact eq ▸ hz

end OAI.NumberTheory.Langlands.RectReader
