module

public import OAI.NumberTheory.Langlands.Panel.PanelBook
import OAI.NumberTheory.Langlands.Panel.PanelBasic
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.RankedMoments

/-! Proof that panels supply books. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

open MeasureTheory ProbabilityTheory Set

-- Left continuity and endpoints follow from the formula for the upper tail.
theorem exists_score {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (f : ℝ → L) (hf : Antitone f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hu : μ.real univ = rk (⊤ : L))
    (h : ∀ t, μ.real (Ici t) = rk (f t)) :
    ∃ F : Score L, F.ge = f := by
  have hm (t) : μ (Ici t) = ENNReal.ofReal (rk (f t)) := by rw [← h, ofReal_measureReal]
  have hi : Antitone (Ici (α := ℝ)) := fun _ _ => Ici_subset_Ici.mpr
  refine ⟨⟨f, ?_, ?_, ?_⟩, rfl⟩
  · intro t
    apply eq_of_le_of_rk_ge (le_iInf₂ fun s hs => hf hs.le)
    rw [← ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), ← hm t]
    have he : Ici t = ⋂ s : Iio t, Ici s.val := by
      ext x
      rw [mem_Ici, mem_iInter]
      constructor
      · exact fun h s => s.property.le.trans h
      · intro hx
        by_contra! hx'
        obtain ⟨s,hs,hs'⟩ := exists_between hx'
        exact hs.not_ge (hx ⟨s,hs'⟩)
    have hi' : Antitone (fun s : Iio t => Ici s.val) := fun _ _ h => hi h
    rw [he, hi'.measure_iInter (fun _ => measurableSet_Ici.nullMeasurableSet)
      (by exact ⟨Classical.arbitrary _,measure_ne_top μ _⟩)]
    refine le_iInf fun s => ?_
    rw [hm]
    exact ENNReal.ofReal_le_ofReal (rk_mono (iInf₂_le s.val s.property))
  · apply eq_of_le_of_rk_ge le_top
    have he : univ = ⋃ t : ℝ, Ici t :=
      (eq_univ_of_forall fun t => mem_iUnion.mpr ⟨t, le_rfl⟩).symm
    rw [← ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), ← hu, ofReal_measureReal, he,
      hi.measure_iUnion]
    refine iSup_le fun t => ?_
    rw [hm]
    exact ENNReal.ofReal_le_ofReal (rk_mono (le_iSup f t))
  · symm
    apply eq_of_le_of_rk_ge bot_le
    have he : (∅ : Set ℝ) = ⋂ t, Ici t := by
      ext x
      simpa using (exists_gt x)
    rw [← ENNReal.ofReal_le_ofReal_iff (rk_nonneg _), rk_bot, ENNReal.ofReal_zero,
      ← measure_empty (μ := μ), he,
      hi.measure_iInter (fun _ => measurableSet_Ici.nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun t => ?_
    rw [hm]
    exact ENNReal.ofReal_le_ofReal (rk_mono (iInf_le f t))

variable {Ω ι : Type} [Fintype ι]
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable (P : Panel Ω C D) (X : C)

theorem finite_scale {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (r) :
    IsFiniteMeasure (ENNReal.ofReal r • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by finiteness) (by finiteness)⟩

theorem real_scale {α : Type*} [MeasurableSpace α] (μ : Measure α) (S)
    {r} (hr : 0 ≤ r) : (ENNReal.ofReal r • μ).real S = r * μ.real S := by
  simp [Measure.real, Measure.smul_apply, ENNReal.toReal_ofReal hr]

omit [LengthComplete D] in
theorem tail (p : Page Ω ι) (x) (t) :
    (ENNReal.ofReal (len C X) • p.gauss P.rate x).real (Ici t) =
      rk (P.slice X (p.point x) t) := by
  rw [real_scale _ _ (Length.nonneg ..), slice_point, ← P.rank_proj]
  rfl

theorem law_slice (p : Page Ω ι) (x) {F : Score (Sb (P.J X))}
    (h : F.ge = P.slice X (p.point x)) :
    F.law = ENNReal.ofReal (len C X) • p.gauss P.rate x := by
  apply F.law_unique
  refine ⟨?_, fun t => by rw [h, tail]⟩
  unfold Page.gauss
  exact finite_scale ..

theorem score_exists (z : BookPoint Ω) :
    ∃ F : Score2 (Sb (P.J X)), F.ge = P.slice X z := by
  obtain ⟨ι,_,p,x,rfl⟩ := z.exists_page
  have : IsProbabilityMeasure (p.gauss P.rate x) := by unfold Page.gauss; infer_instance
  have := finite_scale (p.gauss P.rate x) (len C X)
  obtain ⟨F,hF⟩ := exists_score _ (P.slice_antitone ..) _ (by
    rw [real_scale _ _ (Length.nonneg ..), Sb.rk_top, P.len_J]; simp)
    (P.tail X p x)
  refine ⟨⟨F,?_⟩, hF⟩
  unfold Score.L2
  rw [law_slice P X p x hF]
  have h : MemLp id (↑(2:ℕ) : ENNReal) (p.gauss P.rate x) := by
    unfold Page.gauss
    simpa using memLp_id_gaussianReal 2
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  simpa using h.integrable_norm_pow (by decide)

theorem pair_eq (p : Page Ω ι) (x y) {F G : Score (Sb (P.J X))}
    (hF : F.ge = P.slice X (p.point x)) (hG : G.ge = P.slice X (p.point y)) :
    F.pair G = len C X * P.rate * p.dot x y := by
  obtain ⟨μ,hm,hp,hr⟩ := P.rank_pair p x y
  have he : F.pairLaw G = ENNReal.ofReal (len C X) • μ := by
    apply Score.pairLaw_unique
    refine ⟨finite_scale .., fun s t => ?_⟩
    rw [hF, hG, slice_point, slice_point, real_scale _ _ (Length.nonneg ..),
      ← hr s t X, Length.rk, Mor.Idem.range_seq (P.laws.idem ..) (P.laws.idem ..)
        (P.laws.comm ..)]
    rfl
  unfold Score.pair
  rw [he, integral_smul_measure, ENNReal.toReal_ofReal (Length.nonneg ..),
    smul_eq_mul, hp, mul_assoc]

private theorem pairing_eq {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (x y : Score2 L) : pairing x y = x.toScore.pair y.toScore := by
  rw [pairing, Score2.dist_eq, Score2.dist_eq, Score2.dist_eq, Score2.toScore_zero,
    Score.d2_zero_sq, Score.d2_zero_sq, Score.d2_sq x.l2 y.l2]
  ring

theorem book_exists : ∃ B, P.IsBook X B := by
  choose F hF using P.score_exists X
  refine ⟨⟨_, mul_nonneg (Length.nonneg ..) P.rate_nonneg, F, ?_⟩, rfl,
    fun z t => congrFun (hF z) t⟩
  intro ι _ p x y
  rw [pairing_eq]
  exact P.pair_eq X p x y (hF _) (hF _)

public theorem bookAPI : BookAPI where
  correct _ X := isBook_of_exists _ X (book_exists _ X)
  law P X _ _ p x := law_slice P X p x (funext fun t =>
    (isBook_of_exists _ _ (book_exists _ _)).2 _ t)

end OAI.NumberTheory.Langlands.Panel
