module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Stable
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Compensated price swings

Subtract the expected rank difference from a price swing (difference
of exponential prices between two family members). This gives an
observable uniformly bounded after scaling by squared gap, by deterministic
selection. And it is small in double limit when the model points have to coincide.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology Thermal

variable {Ω K : Type} [Field K] {T : Thermal K} {A : Row Wires}
  {x : Ω → T.Raw A} {y : T.Raw A}

/-- Compensated second-order term in model. -/
def term (M : Model T) (r : ℝ) (v y : T.Raw A) :=
  r^2 * (T.Q v y r - 1 - (rk (M.pt v) - rk (M.pt y))/r)

lemma term_nonneg (M : Model T) {r} (hr : 0 < r) {v : T.Raw A}
    (hv : v.Good) (hy : y.Good) : 0 ≤ term M r v y := by
  unfold term
  refine mul_nonneg (sq_nonneg _) ?_
  have e := (Real.add_one_le_exp _).trans (M.lower hv hy hr)
  linarith

/-- Compensator profile. -/
def Compensator (x : Ω → T.Raw A) (h : Ω → ℝ) : Prop :=
  ∀ (V : T.View) (M : Model V.src) z z',
    Tendsto (fun i => h (z i) - h (z' i)) omega.f
      (𝓝 (rk (V.eval M x z) - rk (V.eval M x z')))

/-- Compensated swing per experiment. -/
def swing (x : Ω → T.Raw A) (y : T.Raw A) (h : Ω → ℝ) (r : ℝ)
    (i : Index) (w : T.Sample i) (a b : Ω) :=
  r^2 * (T.exponential (x a) y r i w - T.exponential (x b) y r i w - (h a - h b)/r)

lemma swing_sub (x : Ω → T.Raw A) (y : T.Raw A) (h : Ω → ℝ) (r : ℝ)
    (i : Index) (w : T.Sample i) (a b c : Ω) :
    swing x y h r i w a c - swing x y h r i w b c = swing x y h r i w a b := by
  unfold swing; ring

private lemma term_sub (M : Model T) (r : ℝ) (v u y : T.Raw A) :
    term M r v y - term M r u y =
      r^2 * (T.Q v y r - T.Q u y r - (rk (M.pt v) - rk (M.pt u))/r) := by
  unfold term; ring

variable [ThreadAPI] (hx : ∀ z, (splice x z).Good) (hy : y.Good)
  {h : Ω → ℝ} (hp : Compensator x h)

include hx hy

include hp in
lemma swing_mean (M : Model T) {r} (hr : 0 < r) (a b : Ω) :
    Tendsto (fun i => Mean.byIntegral (T.μ i) (fun w => swing x y h r i w a b))
      omega.f (𝓝 (term M r (x a) y - term M r (x b) y)) := by
  have ok c : (x c).Good := hx (fun _ => c)
  rw [term_sub]
  simp only [swing, Mean.const_mul, Mean.sub, Mean.const]
  exact (((mean_limit (ok a) hy hr).sub (mean_limit (ok b) hy hr)).sub
    ((hp (.id T) M (fun _ => a) (fun _ => b)).div_const r)).const_mul _

include hp in
lemma swing_sel {r} (hr : 0 < r) (w : ∀ i, T.Sample i) (z z' : Index → Ω) :
    let V := select w
    ∀ M : Model V.src, Tendsto (fun i => swing x y h r i (w i) (z i) (z' i)) omega.f
      (𝓝 (term M r (V.raw (splice x z)) (V.raw y) -
        term M r (V.raw (splice x z')) (V.raw y))) := by
  intro V M
  rw [term_sub]
  have L (z : Index → Ω) :
      Tendsto (fun i => T.exponential (x (z i)) y r i (w i)) omega.f
        (𝓝 (V.src.Q (V.raw (splice x z)) (V.raw y) r)) :=
    select_limit w (hx z) hy hr
  exact (((L z).sub (L z')).sub ((hp V M z z').div_const r)).const_mul _

omit [ThreadAPI] hx hy in
lemma uniform_ci [Nonempty Ω] {P : Index → Ω → ℝ → Prop}
    (mono : ∀ i a, Monotone (P i a))
    (h : ∀ z : Index → Ω, ∃ C, ∀ᶠ i in omega.f, P i (z i) C) :
    ∃ C, ∀ᶠ i in omega.f, ∀ a, P i a C := by
  by_contra! bad
  have bad' C : ∀ᶠ i in omega.f, ∃ a, ¬P i a C := bad C
  obtain ⟨z,hz⟩ := omega.saturation_nat (P := fun i k a => ¬ P i a k) (fun n =>
    (bad' n).mono fun i ⟨a,ha⟩ => ⟨a, fun k hk hk' =>
      ha (mono i a (by exact_mod_cast hk.le) hk')⟩)
  obtain ⟨C,hC⟩ := h z
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨i,hi,hi'⟩ := ((hz k).and hC).exists
  exact hi (mono _ _ hk.le hi')

omit hx hy in
lemma uniform_price [Nonempty Ω] {x y : Ω → T.Raw A}
    (hx : ∀ z, (splice x z).Good) (hy : ∀ z, (splice y z).Good)
    {r} (hr : 0 < r) :
    ∃ C : ℝ, ∀ᶠ i in omega.f, ∀ a w,
      T.price (x a) (y a) r i w ∈ Set.Icc (↑(-C) : EReal) C :=
  uniform_ci (fun _ _ _ _ le b w =>
    ⟨(EReal.coe_le_coe (neg_le_neg le)).trans (b w).1,
      (b w).2.trans (EReal.coe_le_coe le)⟩)
    (fun z => T.rawLaw.price_bounded (hx z) (hy z) hr)

lemma uniform_term [Nonempty Ω] :
    ∃ C : ℝ, ∀ (w : ∀ i, T.Sample i), let V := select w
      ∀ (M : Model V.src) (z : Index → Ω) (r : ℝ), 2 ≤ r →
        term M r (V.raw (splice x z)) (V.raw y) ≤ C := by
  have ys : ∀ z : Index → Ω, (splice (fun _ => y) z).Good := fun _ => hy
  obtain ⟨C,hC⟩ := uniform_price hx ys zero_lt_one
  obtain ⟨D,hD⟩ := uniform_price ys hx zero_lt_one
  refine ⟨100 * (1 + Real.exp (C/1) + Real.exp (D/1)), ?_⟩
  intro w V M z r hr
  apply (M.upper (V.good (hx z)) (V.good hy) hr).trans
  gcongr
  · apply le_of_tendsto (select_limit w (hx z) hy zero_lt_one)
    filter_upwards [hC] with i hi
    exact (le_abs_self _).trans (exponential_le zero_lt_one (hi (z i) _))
  · apply le_of_tendsto (select_limit w hy (hx z) zero_lt_one)
    filter_upwards [hD] with i hi
    exact (le_abs_self _).trans (exponential_le zero_lt_one (hi (z i) _))

include hp

lemma swing_bound [Nonempty Ω] :
    ∃ C, ∀ r : ℝ, 2 ≤ r → ∀ᶠ i in omega.f, ∀ w a b, |swing x y h r i w a b| ≤ C := by
  obtain ⟨C,hC⟩ := uniform_term hx hy
  refine ⟨C+1, fun r hr => omega.eventually_forall.mpr fun w =>
    omega.eventually_forall.mpr fun z => omega.eventually_forall.mpr fun z' => ?_⟩
  let V := select w
  obtain ⟨M⟩ := ThreadAPI.model V.src
  have pos : 0 < r := by linarith
  apply (swing_sel hx hy hp pos w z z' M).abs.eventually (p := (· ≤ C+1))
  apply ge_mem_nhds
  apply lt_of_le_of_lt _ (lt_add_one C)
  exact abs_sub_le_iff.mpr ⟨
    (sub_le_self _ (term_nonneg M pos (V.good (hx z')) (V.good hy))).trans (hC w M z r hr),
    (sub_le_self _ (term_nonneg M pos (V.good (hx z)) (V.good hy))).trans (hC w M z' r hr)⟩

lemma swing_small (w : ∀ i, T.Sample i) (z z' : Index → Ω)
    (he : ∀ V : T.View, ∀ M, V.eval M x z = V.eval M x z')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ i in omega.f, |swing x y h r i (w i) (z i) (z' i)| < ε := by
  let V := select w
  obtain ⟨M⟩ := ThreadAPI.model V.src
  have lim a : Tendsto (fun r => term M r (V.raw (splice x a)) (V.raw y)) atTop
      (𝓝 (dist (M.pt (V.raw (splice x a))) (M.pt (V.raw y))^2/2)) :=
    M.expansion (V.good (hx a)) (V.good hy)
  have L := (lim z).sub (lim z')
  have eqn : M.pt (V.raw (splice x z)) = M.pt (V.raw (splice x z')) := he V M
  rw [eqn, sub_self] at L
  filter_upwards [L.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa)),
    eventually_gt_atTop 0] with r hr pos
  exact (swing_sel hx hy hp pos w z z' M).abs.eventually (gt_mem_nhds hr)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
