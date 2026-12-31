module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.Comp
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir

/-!
# Counting estimate and scaled decay

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

/-! ## Summing rapid bounds against mode counts -/

section

open Real

/-- Polynomial-log counting bound; ω will be squared frequency and w
dimension × multiplicity. -/
def Count {ι : Type} (D : ℕ) (ω w : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ω i ≤ T^2) →
    ∑ i ∈ s, w i ≤ C * T^D * log T

private def vol (D : ℕ) (T : ℝ) := T^D * log T

private lemma vol_nonneg {T : ℝ} (h : 2 ≤ T) (D) : 0 ≤ vol D T :=
  mul_nonneg (pow_nonneg (by linarith) _) (log_nonneg (by linarith))

private lemma vol_two {T : ℝ} (h : 2 ≤ T) (D) :
    vol D (2*T) ≤ (2:ℝ)^(D+1) * vol D T := by
  unfold vol
  rw [mul_pow, log_mul (by norm_num) (by linarith), pow_succ]
  calc
    _ ≤ (2:ℝ)^D * T^D * (log T + log T) :=
      mul_le_mul_of_nonneg_left (add_le_add (log_le_log (by norm_num) h) le_rfl)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    _ = _ := by ring

variable {ι : Type} {ω w : ι → ℝ} {D : ℕ}


private lemma shell {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ T : ℝ, 2 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ω i ≤ T^2) →
      ∑ i ∈ s, w i ≤ C * vol D T)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {T b : ℝ} (hT : 2 ≤ T) (hb : 0 ≤ b) (s : Finset ι)
    (low : ∀ i ∈ s, f i ≤ b * w i)
    (high : ∀ i ∈ s, (ω i / T^2)^(D+1) * f i ≤ b * w i)
    (n : ℕ) (max : ∀ i ∈ s, ω i ≤ ((2:ℝ)^n * T)^2) :
    ∑ i ∈ s, f i ≤ 2 * 2^(D+1) * b * C * vol D T := by
  let k : ℝ := 2^(D+1)
  have k2 : 2 ≤ k := by
    unfold k; rw [pow_succ]
    linarith [show (1:ℝ) ≤ 2^D from one_le_pow₀ (by norm_num)]
  have kp : 0 < k := by linarith
  change _ ≤ 2 * k * b * C * _
  induction n generalizing T b s with
  | zero =>
    refine (Finset.sum_le_sum low).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hc T hT s (by simpa using max)) hb).trans ?_
    rw [mul_assoc (2*k), mul_assoc (2*k), mul_assoc b]
    exact le_mul_of_one_le_left
      (mul_nonneg hb (mul_nonneg hC (vol_nonneg hT D))) (by linarith)

  | succ n ih =>
    let P (i : ι) := ω i ≤ (2*T)^2
    classical
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    have h2 : 2 ≤ 2*T := by linarith
    have ht : 0 < T := by linarith
    have b' := div_nonneg hb (sq_nonneg k)
    let tail := s.filter (fun i => ¬P i)
    have decay (i) (hi : i ∈ s) :
        (ω i / (2*T)^2)^(D+1) * f i ≤ b / k^2 * w i := by
      rw [mul_pow, mul_comm (2^2:ℝ), ← div_div, div_pow,
        pow_right_comm (2:ℝ) 2, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (high i hi) (sq_nonneg _)
    refine (add_le_add (b := b * (C * vol D (2*T))) ?_
      (ih h2 b' tail ?_ (fun i hi => decay i (Finset.mem_filter.mp hi).1)
        (by
          intro i hi
          rw [← mul_assoc, ← pow_succ]
          exact max i (Finset.mem_filter.mp hi).1))).trans ?_
    · refine (Finset.sum_le_sum (fun i hi => low i (Finset.mem_filter.mp hi).1)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc _ h2 _ fun i hi => (Finset.mem_filter.mp hi).2) hb
    · intro i hi
      obtain ⟨hi,out⟩ := Finset.mem_filter.mp hi
      refine le_trans ?_ (decay i hi)
      exact le_mul_of_one_le_left (hf _) (one_le_pow₀ ((one_le_div (by positivity)).mpr
        (le_of_not_ge out)))

    · calc
        _ ≤ b * (C * (k * vol D T)) + 2 * k * (b / k^2) * C * (k * vol D T) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vol_two hT D) hC) hb)
            (mul_le_mul_of_nonneg_left (vol_two hT D) (by positivity))
        _ = (k + 2) * b * C * vol D T := by field_simp
        _ ≤ 2 * k * b * C * vol D T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hb) hC)
            (vol_nonneg hT D)

theorem Count.scaled (h : Count D ω w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε A : ℝ) (f : ι → ℝ),
      0 < ε → ε ≤ 1/2 → 0 ≤ A → (∀ i, 0 ≤ f i) →
      (∀ i, f i ≤ A * ε^(D+1) * w i) →
      (∀ i, (ε^2 * ω i)^(D+1) * f i ≤ A * ε^(D+1) * w i) →
      ∀ s : Finset ι, ∑ i ∈ s, f i ≤ C * A * (ε * log ε⁻¹) := by
  obtain ⟨C,hC,hc⟩ := h
  simp only [mul_assoc] at hc
  refine ⟨2 * 2^(D+1) * C, by positivity, ?_⟩
  intro ε A f he e a hf low high s
  have ht : 2 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ he]; linarith
  obtain ⟨r,hr⟩ := (s.finite_toSet.image ω).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 2)
  have mx (i) (hi : i ∈ s) : ω i ≤ (2^n * ε⁻¹)^2 := by
    refine (hr (Set.mem_image_of_mem ω hi)).trans (hn.le.trans ?_)
    rw [mul_pow]
    exact (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  have high' i (_ : i ∈ s) : (ω i / ε⁻¹^2)^(D+1) * f i ≤ A * ε^(D+1) * w i := by
    rw [inv_pow, div_inv_eq_mul, mul_comm (ω i)]
    exact high i
  refine (shell hC hc hf ht (by positivity : 0 ≤ A * ε^(D+1))
    s (fun i _ => low i) high' n mx).trans ?_
  unfold vol
  exact le_of_eq (by rw [pow_succ ε, inv_pow]; field_simp)

end

/-! ## The shell counting bound (kern:count) -/

section

open Real Function

variable {K : Type} [Group K] [TopologicalSpace K]
variable {H : HilbRep (TimeGroup K)} (d : H.TimeDecomp)
variable (q : LieQuotient K)

/-- Pullback mode. -/
def pull (m : TimeMode q.G) : TimeMode K :=
  (m.1.comp q.proj q.proj_surjective, m.2)

lemma pull_injective : Injective (pull q) :=
  fun _ _ h => TimeMode.ext
    (UDual.comp_injective _ q.proj_surjective (congrArg (fun m => m.1) h))
    (congrArg (fun m => m.2) h)

/-- Dimension times multiplicity in any orthogonal decomposition. -/
def size (m : TimeMode q.G) : ℝ := m.1.dim * (d.mult (pull q m) : ℝ)

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

/-- Laplace eigenvalue. -/
def height (m : TimeMode G) : ℝ := m.2^2 + m.1.casimir

variable (G) in
def dim : ℕ := Module.finrank ℝ (LieAlg G) + 1

/-- Statement of kern:count in the fixed compact metric. -/
def Census : Prop := Count (dim q.G) height (size d q)

variable (G) in
def Cube : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ s : Finset (UDual G),
  (∀ ρ ∈ s, ρ.casimir ≤ T^2) →
    ∑ ρ ∈ s, (ρ.dim : ℝ)^2 ≤ C * T^(Module.finrank ℝ (LieAlg G))

def Window : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual q.G) (a : ℝ) (s : Finset ℝ),
    (∀ t ∈ s, |t-a| ≤ 1) →
    ∑ t ∈ s, (d.mult (pull q (ρ,t)) : ℝ) ≤ C * ρ.dim * log (2 + ρ.casimir + |a|)

private lemma lg {T c a : ℝ} (hT : 2 ≤ T) (hc : 0 ≤ c) (hc' : c ≤ T^2) (ha : |a| ≤ T) :
    log (2 + c + |a|) ≤ 3 * log T := by
  calc
    _ ≤ log (T^3) := log_le_log (by positivity) (by
       nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hT)])
    _ = _ := by rw [log_pow]; norm_num

private lemma intervals {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (f : ℝ → ℝ)
    (h : ∀ a : ℝ, |a| ≤ T → ∀ s : Finset ℝ, (∀ t ∈ s, |t-a| ≤ 1) →
      ∑ t ∈ s, f t ≤ B)
    (s : Finset ℝ) (hs : ∀ t ∈ s, |t| ≤ T) :
    ∑ t ∈ s, f t ≤ (3*T) * B := by
  have hp : 0 ≤ 2*T := by linarith
  let r := Finset.range (⌊2*T⌋₊+1)
  have hr : ∀ t ∈ s, ⌊t+T⌋₊ ∈ r := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (by linarith [(abs_le.mp (hs t ht)).2])))
  rw [← Finset.sum_fiberwise_of_maps_to hr]
  calc
    _ ≤ ∑ _i ∈ r, B := by
      refine Finset.sum_le_sum fun i hi => h (i-T) (abs_le.mpr ?_) _ ?_
      · have : (i : ℝ) ≤ 2*T :=
          (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (Nat.floor_le hp)
        constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i)]
      intro t ht'
      obtain ⟨ht,rfl⟩ := Finset.mem_filter.mp ht'
      have hp' : 0 ≤ t + T := by linarith [(abs_le.mp (hs t ht)).1]
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le hp',Nat.lt_floor_add_one (t+T)]
    _ ≤ _ := by
      simp [r]
      gcongr
      linarith [Nat.floor_le hp]
theorem census (hM : Window d q) (hC : Cube q.G) : Census d q := by
  classical
  obtain ⟨M, hp, hM⟩ := hM
  obtain ⟨C, hc, hC⟩ := hC
  refine ⟨9*M*C, by positivity, fun T hT s hs => ?_⟩
  have h0 : 0 < T := by linarith
  have hl : 0 ≤ log T := log_nonneg (by linarith)
  let b := s.image (fun m => m.1)
  have hb (ρ) (h : ρ ∈ b) : ρ.casimir ≤ T^2 := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    exact (le_add_of_nonneg_left (sq_nonneg m.2)).trans (hs m hm)
  have h : ∀ m ∈ s, m.1 ∈ b := fun m hm => Finset.mem_image_of_mem _ hm
  rw [← Finset.sum_fiberwise_of_maps_to h]
  calc
    _ ≤ ∑ ρ ∈ b, (ρ.dim : ℝ)^2 * (9*M*T*log T) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      let p := {m ∈ s | m.1 = ρ}
      let a := p.image (fun m => m.2)
      have hi : Set.InjOn (fun m : TimeMode q.G => m.2) ↑p := by
        intro m hm n hn e
        exact TimeMode.ext ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) e
      calc
        _ = ρ.dim * ∑ t ∈ a, (d.mult (pull q (ρ,t)) : ℝ) := by
          rw [Finset.sum_image hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [← (Finset.mem_filter.mp hm).2]
          rfl
        _ ≤ ρ.dim * ((3*T) * (M * ρ.dim * (3*log T))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply intervals hT (by positivity)
          · intro x hx t ht
            refine (hM ρ x t ht).trans ?_
            gcongr
            exact lg hT (ρ.casimir_nonneg) (hb ρ hρ) hx
          · intro t ht
            obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
            rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
            exact (le_add_of_nonneg_right m.1.casimir_nonneg).trans
              (hs m (Finset.mem_filter.mp hm).1)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (hC T hT b hb) (by positivity)).trans ?_
      rw [dim, pow_succ]
      exact le_of_eq (by ring)


/-- To change the metric. -/
lemma resize {ι : Type} {D : ℕ} {ω ω' f : ι → ℝ}
    (h : Count D ω f) {A : ℝ} (hA : 1 ≤ A) (he : ∀ i, ω i ≤ A * ω' i) :
    Count D ω' f := by
  obtain ⟨C,hC,h⟩ := h
  have hp : 0 < A := by linarith
  have hl : 0 ≤ log A := log_nonneg hA
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C*A^D*(log A / log 2 + 1), by positivity, fun T hT s hs => ?_⟩
  have ht : 0 < T := by linarith
  have ht' : T ≤ A*T := le_mul_of_one_le_left ht.le hA
  apply (h (A*T) (hT.trans ht') s (fun i hi => (he i).trans ?_)).trans
  · rw [log_mul hp.ne' ht.ne']
    calc
      _ ≤ C*(A*T)^D * (log A / log 2 * log T + log T) := by
        have ht2 := log_le_log (by norm_num) hT
        gcongr
        exact (div_mul_cancel₀ (log A) hl2.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left ht2 (by positivity))
      _ = _ := by rw [mul_pow]; ring
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hs i hi) hp.le |>.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
