module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanProd

/-!
# Independent tuples

The product mean is characterized by invariance under resampling
a single coordinate; or by its product moments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean

open Set Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [CompactSpace X] {I J : Type*}

open scoped Classical

/-- Stationarity under resampling coordinate `i`. -/
def Stationary (m : Mean X) (μ : Mean (I → X)) (i : I) : Prop :=
  ∀ (f : (I → X) → ℝ), Continuous f →
    μ.expect (fun x => m.expect fun a => f (Function.update x i a)) = μ.expect f

private lemma continuous_update_mean (m : Mean X) (i : I) {f : (I → X) → ℝ}
    (cf : Continuous f) :
    Continuous fun x => m.expect fun a => f (Function.update x i a) :=
  m.continuous_mean (cf.comp (continuous_update i))

variable [T2Space X]

private lemma exists_finite (m : Mean X) (s : Finset I) :
    ∃ μ : Mean (I → X), ∀ i ∈ s, Stationary m μ i := by
  induction s using Finset.induction_on with
  | empty =>
    have := m.nonempty
    exact ⟨Classical.ofNonempty, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨μ,hμ⟩ := ih
    let ν := (μ.prod m).map _ (continuous_update i)
    have e (f : (I → X) → ℝ) (cf : Continuous f) :
        ν.expect f = μ.expect (fun x => m.expect fun a => f (Function.update x i a)) :=
      (expect_map _ _ _ cf).trans (expect_prod _ _ (cf.comp (continuous_update i)))
    refine ⟨ν, fun j hj f cf => ?_⟩
    rw [e _ (continuous_update_mean _ _ cf), e _ cf]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simp
    rw [← hμ j hj _ (continuous_update_mean _ _ cf)]
    refine μ.congr fun x => ?_
    simp only [Function.update_comm (show i ≠ j from fun h => hi (h ▸ hj))]
    exact m.swap m (cf.comp ((continuous_update (A := fun _ => X) i).comp
      (((continuous_update j).comp ((continuous_const (y := x)).prodMk continuous_snd)).prodMk
        continuous_fst)))

lemma exists_stationary (m : Mean X) :
    ∃ μ : Mean (I → X), ∀ i, Stationary m μ i := by
  obtain ⟨μ,hμ⟩ := simultaneous (fun (s : Finset I) μ => ∀ i ∈ s, Stationary m μ i)
    (by
      intro s
      simp only [Stationary, ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_expect _) (continuous_expect _))
    (exists_finite m)
    (fun s t => ⟨s ∪ t, fun _ h =>
      ⟨fun i hi => h i (Finset.mem_union_left _ hi),
       fun i hi => h i (Finset.mem_union_right _ hi)⟩⟩)
  exact ⟨μ, fun i => hμ {i} i (Finset.mem_singleton_self _)⟩

/-- Mean of an iid family. -/
def iid (m : Mean X) (I : Type*) : Mean (I → X) := m.exists_stationary.choose

lemma stationary_iid (m : Mean X) (i : I) : Stationary m (m.iid I) i :=
  m.exists_stationary.choose_spec i

lemma expect_iid_update [d : DecidableEq I] (m : Mean X) (i : I) (f : (I → X) → ℝ)
    (cf : Continuous f) :
    (m.iid I).expect (fun x => m.expect fun a => f (Function.update x i a)) =
      (m.iid I).expect f := by
  have := m.stationary_iid i
  unfold Stationary at this
  rw [Subsingleton.elim d (fun _ _ => Classical.propDecidable _)]
  exact this f cf

omit [CompactSpace X] [T2Space X] in
lemma moment_stationary (m : Mean X) (μ : Mean (I → X)) (h : ∀ i, Stationary m μ i)
    (e : J → I) (he : Function.Injective e)
    (s : Finset J) (f : J → X → ℝ) (cf : ∀ i, Continuous (f i)) :
    μ.expect (fun x => ∏ i ∈ s, f i (x (e i))) = ∏ i ∈ s, m.expect (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [← h (e i) (fun x => ∏ i ∈ insert i s, f i (x (e i)))
      (continuous_finsetProd _ fun j _ => (cf j).comp (continuous_apply (e j))),
      Finset.prod_insert hi, ← ih, ← expect_const_mul]
    refine μ.congr fun x => ?_
    rw [← m.expect_mul_const]
    refine m.congr fun a => ?_
    rw [Finset.prod_insert hi, Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => congrArg _ <|
      Function.update_of_ne (he.ne (ne_of_mem_of_not_mem hj hi)) _ _)

lemma expect_iid_prod (m : Mean X) (s : Finset I) (f : I → X → ℝ)
    (cf : ∀ i, Continuous (f i)) :
    (m.iid I).expect (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, m.expect (f i) :=
  moment_stationary _ _ m.stationary_iid id Function.injective_id s f cf

lemma ext_pi (μ ν : Mean (I → X)) (h : ∀ (s : Finset I) (f : I → X → ℝ),
    (∀ i, Continuous (f i)) →
    μ.expect (fun x => ∏ i ∈ s, f i (x i)) = ν.expect (fun x => ∏ i ∈ s, f i (x i))) :
    μ = ν := by
  apply ext_of_mul μ ν (fun p => ∃ (s : Finset I) (f : I → X → ℝ),
    (∀ i, Continuous (f i)) ∧ p = fun x => ∏ i ∈ s, f i (x i))
  · exact ⟨∅, fun _ _ => 0, fun _ => continuous_const, by simp⟩
  · rintro _ _ ⟨s,f,cf,rfl⟩ ⟨t,g,cg,rfl⟩
    refine ⟨s ∪ t, fun i x => (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1),
      (fun i => ?_), funext fun x => ?_⟩
    · apply Continuous.mul
      · by_cases e : i ∈ s <;> simp [e, continuous_const, cf]
      · by_cases e : i ∈ t <;> simp [e, continuous_const, cg]
    · rw [Pi.mul_apply, Finset.prod_mul_distrib, ← Finset.prod_filter,
        ← Finset.prod_filter]
      simp
  · intro x y e
    exact funext fun i => sep _ _ fun _ cf =>
      e _ (cf.comp (continuous_apply i))
        ⟨{i}, _, fun _ => cf, by simp [Function.comp_def]⟩
  · rintro _ _ ⟨_,_,cf,rfl⟩; exact h _ _ cf

lemma iid_unique (m : Mean X) (μ : Mean (I → X)) (h : ∀ i, Stationary m μ i) :
    μ = m.iid I :=
  ext_pi _ _ fun s f cf =>
    (moment_stationary m μ h _ Function.injective_id s f cf).trans
      (m.expect_iid_prod s f cf).symm

lemma iid_reindex (m : Mean X) (e : J → I) (he : Function.Injective e) :
    (m.iid I).map (fun x j => x (e j)) (continuous_pi fun _ => continuous_apply _) = m.iid J :=
  ext_pi _ _ fun s f cf => (expect_map _ _ _
    (continuous_finsetProd _ fun i _ => (cf i).comp (continuous_apply i))).trans
    ((moment_stationary m _ m.stationary_iid e he s f cf).trans
      (m.expect_iid_prod s f cf).symm)

lemma Full.iid {m : Mean X} (hm : m.Full) (I : Type*) : (m.iid I).Full := by
  let μ := m.iid I
  let S := μ.support
  have update (x) (hx : x ∈ S) (i : I) (a : X) : Function.update x i a ∈ S := by
    intro f cf hf e
    have c y : Continuous fun b => f (Function.update y i b) :=
      cf.comp ((continuous_update (A := fun _ => X) i).comp
        ((continuous_const (y := y)).prodMk continuous_id))
    exact hm.eq_zero (c x) (fun _ => hf _)
      (hx _ (continuous_update_mean m i cf) (fun y => m.nonneg (c y) (fun _ => hf _))
        ((m.stationary_iid i f cf).trans e)).le a
  refine μ.full_iff.mpr (eq_univ_of_forall fun x => ?_)
  obtain ⟨y,hy,_⟩ := μ.exists_support_ge (continuous_const (y := 0))
  let z (s : Finset I) (i) := if i ∈ s then x i else y i
  have hz (s : Finset I) : z s ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa [z] using hy
    | @insert i s _ ih =>
      have e : z (insert i s) = Function.update (z s) i (x i) := by
        ext j; by_cases h : j = i
        · subst j; simp [z]
        · simp [z, h]
      rw [e]
      exact update _ ih _ _
  have t : Tendsto z atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i =>
    tendsto_const_nhds.congr' ((eventually_ge_atTop ({i} : Finset I)).mono fun s hs =>
      (ite_eq_left (hs (Finset.mem_singleton_self i))).symm)
  exact μ.isClosed_support.mem_of_tendsto t (.of_forall hz)

/-- Resample any fixed block of coordinates independently. -/
lemma iid_mask (m : Mean X) (p : I → Prop) [DecidablePred p] (f : (I → X) → ℝ)
    (cf : Continuous f) :
    (m.iid I).expect (fun x => (m.iid I).expect fun y =>
      f (fun i => if p i then y i else x i)) = (m.iid I).expect f := by
  let merge (z : (I → X) × (I → X)) i := if p i then z.2 i else z.1 i
  have c : Continuous merge := continuous_pi fun i => by
    by_cases h : p i
    · simp only [merge, ite_eq_left h]; exact (continuous_apply i).comp continuous_snd
    · simp only [merge, ite_eq_right h]; exact (continuous_apply i).comp continuous_fst
  let μ := m.iid I
  suffices e : (μ.prod μ).map merge c = μ from
    (expect_prod μ μ (cf.comp c)).symm.trans
      ((expect_map _ merge c cf).symm.trans (congrArg (·.expect f) e))
  refine ext_pi _ _ (fun s g cg => ?_)
  rw [expect_map, expect_iid_prod m s g cg]
  · calc
      _ = (μ.prod μ).expect (fun z =>
            (∏ i ∈ s.filter (¬p ·), g i (z.1 i)) * ∏ i ∈ s.filter p, g i (z.2 i)) :=
        congr _ (fun z => by
          rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun i _ => by by_cases h : p i <;> simp [merge,h]))
      _ = _ := by
        have ct t : Continuous (fun x : I → X => ∏ i ∈ t, g i (x i)) :=
          continuous_finsetProd _ fun i _ => (cg i).comp (continuous_apply i)
        rw [expect_prod_mul μ μ (ct _) (ct _), m.expect_iid_prod _ g cg,
          m.expect_iid_prod _ g cg, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  · exact continuous_finsetProd _ fun i _ => (cg i).comp (continuous_apply i)

lemma iid_map [CompactSpace Y] [T2Space Y] (m : Mean X) (n : Mean Y)
    (f : I → X → Y) (cf : ∀ i, Continuous (f i)) (h : ∀ i, m.map _ (cf i) = n) :
    (m.iid I).map (fun x i => f i (x i))
      (continuous_pi fun i => (cf i).comp (continuous_apply i)) = n.iid I := by
  refine ext_pi _ _ fun s g cg => ?_
  rw [expect_map, n.expect_iid_prod _ _ cg]
  · refine (m.expect_iid_prod s _ fun i => (cg i).comp (cf i)).trans ?_
    exact Finset.prod_congr rfl fun i _ =>
      (expect_map m _ (cf i) (cg i)).symm.trans (congrArg (·.expect (g i)) (h i))
  · exact continuous_finsetProd _ fun i _ => (cg i).comp (continuous_apply i)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
