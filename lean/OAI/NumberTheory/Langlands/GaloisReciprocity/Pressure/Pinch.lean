module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fold

/-!
# Good finite clips exist
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ProbabilityTheory Filter _root_.MeasureTheory Topology

lemma exists_clip {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ f, Clip f R η ∧ (Set.range f).Finite := by
  let p (x : ℝ) := min R (max x 0)
  let g (x : ℝ) := η * ⌊p x / η⌋₊
  have mono : Monotone g := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right (min_le_min_left _ (max_le_max_right _ h))
        hη.le))) hη.le
  have nn (x) : 0 ≤ g x := by unfold g; positivity
  have le (x) : g x ≤ p x := by
    dsimp [g,p]
    rw [mul_comm,← le_div_iff₀ hη]
    exact Nat.floor_le (by positivity)
  have ge (x) : p x ≤ g x + η := by
    have := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (p x / η))
    unfold g
    linarith
  refine ⟨fun x => g x - g (-x), ⟨by simp, fun x y h =>
    sub_le_sub (mono h) (mono (neg_le_neg h)), ?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (nn _)).trans ((le _).trans (min_le_left _ _)),
        (sub_le_self _ (nn _)).trans ((le _).trans (min_le_left _ _))⟩
  · intro x
    have bnd (y) : g y ≤ |y| :=
      (le _).trans ((min_le_right _ _).trans (max_le (le_abs_self y) (abs_nonneg y)))
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (nn _)).trans (bnd x),
        (sub_le_self _ (nn _)).trans (by simpa using bnd (-x))⟩
  · intro x
    rw [show max (-R) (min R x) = p x - p (-x) by unfold p; grind]
    rw [abs_le]
    constructor <;> linarith [ge x, ge (-x), le x, le (-x)]
  · have fin : (Set.range g).Finite := by
      refine ((Set.finite_Iic ⌊R / η⌋₊).image (fun n : ℕ => η * n)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨_, Nat.floor_mono (div_le_div_of_nonneg_right (min_le_left _ _) hη.le), rfl⟩
    refine (fin.image2 (· - ·) fin).subset ?_
    rintro _ ⟨x,rfl⟩
    exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)

lemma Clip.error_limit {R η : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, Clip (f n) (R n) (η n)) :
    Tendsto (fun n => ∫ x, (f n x - x)^2 ∂gaussianReal 0 1) atTop (𝓝 0) := by
  rw [show (𝓝 0) = (𝓝 (∫ _x, (0:ℝ) ∂gaussianReal 0 1)) by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 4*x^2)
  · exact .of_forall fun n => (((hf n).mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_le_sq.mpr ((hf n).le_abs x), sq_nonneg (f n x + x)]
  · have hi : MemLp id 2 (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
    exact hi.integrable_sq.const_mul _
  · refine .of_forall fun x => ?_
    rw [show (0:ℝ) = 0^2 by simp]
    apply Tendsto.pow
    apply squeeze_zero_norm' _ hη
    filter_upwards [hR.eventually (eventually_ge_atTop |x|)] with n hn
    rw [Real.norm_eq_abs]
    simpa [min_eq_right (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1] using (hf n).approx x

lemma eventually_clip {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ η : ℝ, 0 < η →
      ∃ f, Clip f R η ∧ (Set.range f).Finite ∧ (∫ x, (f x - x)^2 ∂gaussianReal 0 1) ≤ ε := by
  rw [eventually_atTop]
  by_contra! h
  choose R hR η hη fail using fun n : ℕ => h n
  let d := fun n : ℕ => min (η n) (1 / ((n:ℝ)+1))
  have hd (n) : 0 < d n := lt_min (hη n) (by positivity)
  choose f hf fin using fun n => exists_clip ((Nat.cast_nonneg n).trans (hR n)) (hd n)
  have ht : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (hd n).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have l := Clip.error_limit (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop) ht hf
  obtain ⟨n, hn⟩ := (l.eventually (ge_mem_nhds hε)).exists
  refine (fail n (f n) ?_ (fin n)).not_ge hn
  exact { hf n with approx := fun x => ((hf n).approx x).trans (min_le_left _ _) }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
