module

public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.FRep.Exceptional
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.QPurity
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.FRep.UnramifiedAt.FrobRes
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.StableRoots
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SparseInduction

/-!
# Weight theorem from purity over Q
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Langlands

set_option autoImplicit false

open _root_.Filter Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

section

/-! Determine spectrum by induction to Q -/

private theorem ascend {f : ClosureHom ℚ F} {v : FinPlace F}
    {Y : FRep (QpBar p) (AbsGal ℚ)} (hg : Y.BigGood (v.restrict f.base)) {w : ℤ}
    (hy : Y.WeightAt (v.restrict f.base) w) :
    (Y.galRes f).WeightAt v w := by
  intro x hx
  rw [hg.unramifiedAt.aFrobRoots_galRes f rfl] at hx
  obtain ⟨y,hy',rfl⟩ := Multiset.mem_map.mp hx
  have h := (hy y hy').pow (v.inertiaDegOf f.base)
  rwa [Real.rpow_pow_comm (by positivity), ← Nat.cast_pow,
    FinPlace.q_pow_inertiaDegOf rfl] at h

variable [IndFrobAPI] [RecognitionTheorem]

theorem spectrum (sp : QPurity) (hx : X.TraceOK) (b : X.ArithmeticBound ι E β) :
    X.WeightSpectrum {v | X.BigGood v} (spanWeights X β) := by
  let f : ClosureHom ℚ F := .of (algebraMap ℚ F)
  have ti := hx.galInd f
  have bound := b.galInd hx.finitelyRamified f
  have := bound.finite
  have ri := RecognitionTheorem.arithmetic ti
    (bound.extend (IntermediateField.le_normalClosure E))
  have si := @sp _ _ _ _ _ (normalClosure.normal ℚ E _) _ ti ri
  have go (Y : FRep (QpBar p) (AbsGal ℚ)) (hy : Y.IsSubquotient (X.galInd f)) :
      (Y.galRes f).WeightSpectrum {v | X.BigGood v} (spanWeights X β) := by
    induction Y using ses_induction with
    | zero Y h => exact .zero h
    | step U Y V e hs ih =>
      refine .extension (e.galRes f) ?_ (ih (e.isSubquotient_right.trans hy))
      have hq := e.isSubquotient_left.trans hy
      obtain ⟨_,⟨w,rfl,ws,wz⟩,_,wp⟩ := si U hs hq
      have key (v : FinPlace F) (hv : X.BigGood v) : (U.galRes f).WeightAt v w := by
        have g : (X.galInd f).BigGood (v.restrict f.base) := by
          rw [BigGood, FinPlace.p_restrict]
          exact BigGoodPrime.galInd hv f
        exact ascend (g.of_subquotient hq) (wp _ g)
      exact .of_pure (w := w) ⟨w,rfl,ws,fun g => wz (g.galInd f)⟩
        (goodWeight_iff.mpr (hx.eventually_bigGood.mono key)) key
  apply (go _ (.refl (X.galInd f))).of_isSubquotient
  have h : X.Embeds ((X.galInd f).galRes f) := X.embeds_ind_comp (f.injective_galMap f.finite)
  exact h.isSubquotient

end

/-! Full weights theorem and comparison -/

open scoped Classical

private theorem span_enum {N : ℕ} (h : 2 * β < N) :
    ∀ z ∈ spanWeights X β, ∃ i : Fin N, (i.val : ℤ) = z := by
  rintro _ ⟨w,rfl,t,_⟩
  exact ⟨⟨w, by exact_mod_cast t.trans_lt h⟩, rfl⟩

variable [IndFrobAPI] [RecognitionTheorem]

private theorem select (sp : QPurity) (hx : X.TraceOK)
    (b : X.ArithmeticBound ι E β) (w : ℕ) {v} (hv : X.BigGood v) :
    (X.aFrobRoots v).filter (fun x => HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2)))
      = (X.weightBlock w).aFrobRoots v := by
  obtain ⟨N,hn⟩ := exists_nat_gt (max (2 * β) w)
  rw [max_lt_iff] at hn
  exact (spectrum sp hx b).filter_roots hx.semisimple (span_enum hn.1) hv
    (by exact_mod_cast hn.2)

variable [WeightCyclo] [PNT.FrobeniusDensity]

private theorem weighted (sp : QPurity) (hx : X.TraceOK) (b : X.ArithmeticBound ι E β) :
    X.Weighted ι E β := by
  have sx := spectrum sp hx b
  have r := RecognitionTheorem.arithmetic hx b
  have ok (w : ℕ) : (X.weightBlock w).TraceOK :=
    hx.of_subquotient (X.embeds_sub _).isSubquotient
  have roots w v (hv : X.BigGood v) : RootsOver ι E ((X.weightBlock w).aFrobRoots v) := by
    rw [← select sp hx b w hv]
    exact filter_over (r.roots hv) _
  have int w v (hv : X.BigGood v) :
      ∀ x ∈ (X.weightBlock w).aFrobRoots v, IsIntegral ℤ x := by
    rw [← select sp hx b w hv]
    exact fun x hx => r.integral v hv x (Multiset.mem_filter.mp hx).1
  have bound w : (X.weightBlock w).IntegralBound ι E ((w : ℝ) / 2) := by
    refine integralBound_iff.mpr ⟨r.finite, by positivity, ?_, traceGrowth_of_roots ?_⟩
    · exact hx.eventually_bigGood.degreeOne.mono fun v hv =>
        descent_aFrobTrace_of_roots (roots w v hv)
    · filter_upwards [hx.eventually_bigGood.degreeOne] with v hv x hx
      refine ⟨int w v hv x hx, ?_⟩
      simpa using (sx.pure_block (v := v) hv w x hx).le
  exact {
    characterize := fun _ hv _ _ => sx.characterize hv
    pure := fun w _ hv => sx.pure_block hv w
    weight := X.weightBlock_good
    vanishes := fun w hw => sx.vanishes (by
      rintro ⟨z,hz,t,_⟩
      obtain rfl : z = w := by exact_mod_cast hz
      exact hw.not_ge t)
    decompose := fun _ h => sx.decompose hx.semisimple (span_enum h)
    internal := fun N h => by
      have eqn : (fun x : (i : Fin N) → X.weightBlock i => ∑ i, (x i).val)
          = ⇑(X.weightSum N) := by
        funext x
        rw [weightSum, piDesc_apply]
        rfl
      rw [eqn]
      exact sx.bijective hx.semisimple (span_enum h)
    roots := roots
    integral := int
    bound := bound
    finite := by
      have b₀ := bound 0
      rw [Nat.cast_zero, zero_div] at b₀
      exact b₀.finite_image_zero (ok _)
    coeff := fun g => by
      apply top_unique
      apply le_weightSub
      apply GoodWeight.sub
      apply goodWeight_simple
      intro Y hs hq
      obtain ⟨_,⟨w,rfl,_,hz⟩,t,_⟩ := sx Y hs hq
      rwa [hz g] at t
    real := fun h w => (X.weightBlock_good w).real (ok _) (bound w).traceField h
    simple := by
      intro Y hs hq
      obtain ⟨_,⟨w,rfl,_⟩,t⟩ := sx Y hs hq
      exact ⟨w,t⟩
    generated := by
      intro K _ _ f Y hs g
      have sy := (spectrum sp (hx.galRes f) (b.galRes f hx.finitelyRamified)).generated g
      obtain ⟨w,_,t⟩ := sy Y hs (.refl _)
      exact ⟨w,t⟩
  }

public theorem weightOfQ (sp : QPurity) : WeightTheorem where
  weighted h b := weighted sp h b
  blocks h b hy s w := by
    have r := RecognitionTheorem.arithmetic h b
    have pair := RecognitionTheorem.pair h hy r s
    have b' := (RecognitionTheorem.transfer h hy r s).arithmeticBound hy.finitelyRamified
    filter_upwards [h.eventually_bigGood.degreeOne, hy.eventually_bigGood.degreeOne]
      with v hv hv'
    apply pair_aFrobTrace_of_roots
    rw [← select sp h b w hv, ← select sp hy b' w hv']
    exact filter_same (pair.roots hv hv') _

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
