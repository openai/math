module

public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
public import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Recording.CrossMoment
import OAI.NumberTheory.Langlands.Recording.Grading.GradingLaw

/-!
# Width retained after recording

Also allows changing charges, in which case compare with original
width tested at the conditional expectation given sector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
  {I S L R : Type} [Fintype I] [Fintype L] [LinearOrder L] [Fintype R] [LinearOrder R]
  [Fintype S] {X : S → C} {p : S → Equiv.Perm I} {A : Room I C} {P : A.PairLayers L}
  {r : Label S I L R} {F : Score (Sb (bipro X))} {ε : ℝ} {hr : Ordered r}

omit [Tensor C] [TensorMeasured C] in
lemma chargeRms_sq (X : S → C) (x : S → ℝ) :
    Score.chargeRms X x ^ 2 = ∑ s, bipro.share X s * x s ^ 2 := by
  simp only [Score.chargeRms_sq, Finset.sum_div, bipro.share, div_mul_eq_mul_div]

variable [DecidableEq I]

variable (p P r) in
def cond (g : R → S → ℝ) (s : S) : ℝ :=
  ∑ l, chance p P s l * g (r s l) s


variable (g : R → S → ℝ)

abbrev test (z) (a : Fiber r z) := g z a.1.1

variable (X p P r) in
def testRms := √(∑ z, weight X p P r z * Score.chargeRms (out X p P r z) (test g z)^2)

variable (X p P r) in
omit [LinearOrder L] [LinearOrder R] [DecidableEq I] [TensorMeasured C] in
lemma testRms_sq [∀ z, Fintype (Fiber r z)] :
    testRms X p P r g ^2 =
      ∑ z, weight X p P r z * ∑ a, bipro.share (out X p P r z) a * test g z a^2 := by
  rw [testRms, Real.sq_sqrt]
  · simp_rw [chargeRms_sq]
  · exact Finset.sum_nonneg fun z _ => mul_nonneg (weight_nonneg ..) (sq_nonneg _)

omit [DecidableEq I] in
lemma Drift.abs_error [∀ z, Fintype (Fiber r z)] (h : Drift p P hr F ε) (he : 0 ≤ ε)
    (o : LinearOrder S) :
    |∑ z, weight X p P r z * ∑ a, bipro.share (out X p P r z) a *
      (test g z a * error p P hr F o z a)| ≤ testRms X p P r g * ε :=
  (CrossMoment.weighted (fun z => weight_nonneg X p P r z) fun z =>
    CrossMoment.weighted (bipro.share_nonneg (out X p P r z))
      fun a => CrossMoment.prod (test g z a) (error p P hr F o z a)).abs_le
        (Real.sqrt_nonneg _) he (testRms_sq ..).ge (h o)

lemma Drift.cond_width (h : Drift p P hr F ε) (he : 0 ≤ ε) (hf : F.L2)
    (hp : ∀ i j, (P i j).Valid) :
    F.width (cond p P r g) ≤
      ∑ z, weight X p P r z * (grade p P r F z).width (test g z)
      + 2 * testRms X p P r g * ε := by
  obtain ⟨o,q,hq⟩ := Score.exists_width_eq_headMean (X := X) (cond p P r g)
  rw [hq F hf]
  let := fun z => Fintype.ofFinite (Fiber r z)
  have hi := integrate X p P r (fun z s _ => g z s * (F.headMean q s - F.headMean o s))
  simp only [← mul_assoc (chance ..), ← Finset.sum_mul] at hi
  unfold cond
  rw [← hi]
  rw [two_mul, add_mul]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add
    (abs_le.mp (h.abs_error g he o)).2 (neg_le.mp (abs_le.mp (h.abs_error g he q)).1)))
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_sub, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ..)
  refine le_trans ?_ (add_le_add_left (Score.le_width_headMean
    ((grading X p hr hp).l2 hf z) (hr.order o z) (hr.order q z) _) _)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold test error
  exact le_of_eq (by ring)

omit [DecidableEq I] in
lemma Drift.width (h : Drift p P hr F ε) (he : 0 ≤ ε) (hf : F.L2)
    (hp : ∀ i j, (P i j).Valid) (ha : A.Pos) (x : S → ℝ) :
    F.width x ≤
      ∑ z, weight X p P r z * (grade p P r F z).width (fun a => x a.1.1)
      + 2 * Score.chargeRms X x * ε := by
  classical
  have hc : cond p P r (fun _ => x) = x := by
    funext s
    rw [cond, ← Finset.sum_mul, sum_chance p P hp ha, one_mul]
  have ht : testRms X p P r (fun _ => x) = Score.chargeRms X x := by
    apply (sq_eq_sq₀ (by exact Real.sqrt_nonneg _) (Score.chargeRms_nonneg ..)).mp
    rw [testRms_sq, chargeRms_sq]
    refine (integrate X p P r (fun _ s _ => x s ^ 2)).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, sum_chance p P hp ha, one_mul]
  simpa only [hc,ht] using h.cond_width (fun _ => x) he hf hp

end OAI.NumberTheory.Langlands.Recording.Record
