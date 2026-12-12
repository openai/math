module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.Certificates

/-!
# Operations on height certificates

Multiply and truncate certificates. A low-order term in a product comes from low-order
terms in both factors, and the discarded terms have controlled evaluation error.
-/

public section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open OAI.NumberTheory.Transcendence.Schanuel Places Calibration

variable {m : HeightBudget}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {cut d P Q d' P' Q' r b : ℝ} {S : Shot} {v : Place}

lemma affineBudget_diag (r b P) : affineBudget r b P P = b * P := by unfold affineBudget; ring

lemma affineBudget_mono (hr : 0 ≤ r) (hb : r ≤ b) (hP : P ≤ P') (hQ : Q ≤ Q') :
    affineBudget r b P Q ≤ affineBudget r b P' Q' := by
  unfold affineBudget
  exact add_le_add (mul_le_mul_of_nonneg_left hP hr)
    (mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hb))

lemma HeightBudget.localBound_mono (hS : m.good S) (hP : P ≤ P') (hQ : Q ≤ Q') (hd : d' ≤ d) :
    m.localBound S P Q d ≤ m.localBound S P' Q' d' := by
  obtain ⟨hr, hb, _⟩ := m.sound (m.shot hS)
  exact sub_le_sub (affineBudget_mono hr hb hP hQ) (div_le_div_of_nonneg_right hd
    (mul_nonneg (by norm_num) (S.h_pos m.k_pos m.a).le))

lemma HeightBudget.globalBound_mono (he : m.env v r b) (hP : P ≤ P') (hQ : Q ≤ Q') (hd : d ≤ d') :
    m.globalBound r b P Q d ≤ m.globalBound r b P' Q' d' := by
  obtain ⟨hr, hb, _⟩ := m.sound he
  exact add_le_add (affineBudget_mono hr hb hP hQ)
    (mul_le_mul_of_nonneg_left hd (mul_nonneg hr m.rate_nonneg))

lemma HeightBudget.localBound_add_one (hS : m.good S) :
    S.v.a + m.localBound S P Q d ≤ m.localBound S (P+1) Q d := by
  have ha := (m.sound (m.shot hS)).2.2
  rw [← S.map_a] at ha
  unfold HeightBudget.localBound affineBudget
  linear_combination ha

lemma HeightBudget.globalBound_add_one (he : m.env v r b) :
    v.a + m.globalBound r b P Q d ≤ m.globalBound r b (P+1) Q d := by
  have ha := (m.sound he).2.2
  unfold HeightBudget.globalBound affineBudget
  linear_combination ha

lemma HeightBudget.localBound_add :
    m.localBound S (P+P') (Q+Q') (d+d') = m.localBound S P Q d + m.localBound S P' Q' d' := by
  unfold HeightBudget.localBound affineBudget; ring

lemma HeightBudget.globalBound_add :
    m.globalBound r b (P+P') (Q+Q') (d+d') = m.globalBound r b P Q d + m.globalBound r b P' Q' d' := by
  unfold HeightBudget.globalBound affineBudget; ring

variable {f g : Shot → ComplexMatrix X}

lemma BoundedTerm.mul (h : BoundedTerm m cut f d P Q) (k : BoundedTerm m cut g d' P' Q')
    (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    BoundedTerm m cut (fun S => f S * g S) (d+d') (P+P') (Q+Q') where
  reaches S hS := by
    rw [HeightBudget.localBound_add]
    exact (h.reaches S hS).mul (k.reaches S hS)
  exact_match hc := by
    obtain ⟨p, mf, yf⟩ := h.exact_match ((le_add_of_nonneg_right hd').trans_lt hc)
    obtain ⟨q, mg, yg⟩ := k.exact_match ((le_add_of_nonneg_left hd).trans_lt hc)
    refine ⟨p*q, ?_, ?_⟩
    · intro S hS z hu ht
      rw [Laurent.run_mul, mf S hS z hu ht, mg S hS z hu ht]
    · intro v r b he
      rw [HeightBudget.globalBound_add]
      exact (yf v r b he).mul (yg v r b he)

lemma BoundedTerm.mul_print (h : BoundedTerm m cut f d P Q) (hd : 0 ≤ d)
    (k : BoundAtCutoff m cut g d' P' Q') :
    BoundAtCutoff m cut (fun S => f S * g S) (d+d') (P+P') (Q+Q') := by
  induction k with
  | single hw k => exact .single (add_nonneg hd hw) (h.mul k hd hw)
  | add _ _ ih₁ ih₂ =>
    simp only [mul_add, ← add_assoc]
    exact ih₁.add ih₂
  | mono _ hw hp hq ih =>
    exact ih.mono (by gcongr) (by gcongr) (by gcongr)
  | congr _ e ih =>
    exact ih.congr fun S hS => by rw [e S hS]

lemma BoundAtCutoff.mul (h : BoundAtCutoff m cut f d P Q) (k : BoundAtCutoff m cut g d' P' Q') :
    BoundAtCutoff m cut (fun S => f S * g S) (d+d') (P+P') (Q+Q') := by
  induction h with
  | single hw h => exact h.mul_print hw k
  | @add _ _ _ p _ _ _ ih₁ ih₂ =>
    simp only [add_mul, show p + 1 + P' = (p + P') + 1 by ring]
    exact ih₁.add ih₂
  | mono _ hw hp hq ih =>
    exact ih.mono (by gcongr) (by gcongr) (by gcongr)
  | congr _ e ih =>
    exact ih.congr fun S hS => by rw [e S hS]

lemma BoundAtCutoff.reaches_at (h : BoundAtCutoff m cut f d P Q) {w : ℝ} (hw : w ≤ max 0 d) :
    HasLocalBound m f P Q w := by
  intro S hS
  induction h with
  | single hd h =>
    rw [max_eq_right hd] at hw
    exact (h.reaches S hS).mono (HeightBudget.localBound_mono hS le_rfl le_rfl hw)
  | add _ _ ih₁ ih₂ =>
    exact ((ih₁ hw).add (ih₂ hw)).mono (HeightBudget.localBound_add_one hS)
  | mono _ hd hp hq ih =>
    exact (ih (hw.trans (max_le_max le_rfl hd))).mono
      (HeightBudget.localBound_mono hS hp hq le_rfl)
  | congr _ e ih =>
    rw [← e S hS]
    exact ih hw

lemma BoundAtCutoff.reaches (h : BoundAtCutoff m cut f d P Q) : HasLocalBound m f P Q d :=
  h.reaches_at (le_max_right ..)

lemma BoundAtCutoff.reaches_zero (h : BoundAtCutoff m cut f d P Q) : HasLocalBound m f P Q 0 :=
  h.reaches_at (le_max_left ..)

/-- Clipping a tape. -/
lemma BoundAtCutoff.clip (h : BoundAtCutoff m cut f d P Q) :
    ∃ p, TruncationBound m cut p f P Q := by
  induction h with
  | @single f wt P Q hw h =>
    have r0 : HasLocalBound m f P Q 0 := (BoundAtCutoff.single hw h).reaches_zero
    rcases lt_or_ge wt cut with lt | ge
    · obtain ⟨p, mf, yf⟩ := h.exact_match lt
      refine ⟨p, r0, ?_, ?_⟩
      · intro v r b he
        exact (yf v r b he).mono (HeightBudget.globalBound_mono he le_rfl le_rfl lt.le)
      · intro S hS z hu ht
        rw [mf S hS z hu ht, sub_self]
        exact .zero
    · refine ⟨0, r0, (fun _ _ _ _ => .zero), ?_⟩
      intro S hS z hu ht
      rw [Laurent.run_zero, zero_sub]
      exact ((h.reaches S hS).mono (HeightBudget.localBound_mono hS le_rfl le_rfl ge)).neg
  | add h k ih₁ ih₂ =>
    obtain ⟨p, cp⟩ := ih₁
    obtain ⟨q, cq⟩ := ih₂
    refine ⟨p+q, (h.add k).reaches_zero, ?_, ?_⟩
    · intro v r b he
      exact ((cp.global v r b he).add (cq.global v r b he)).mono
        (HeightBudget.globalBound_add_one he)
    · intro S hS z hu ht
      rw [Laurent.run_add, add_sub_add_comm]
      exact ((cp.error S hS z hu ht).add (cq.error S hS z hu ht)).mono
        (HeightBudget.localBound_add_one hS)
  | mono h hd hp hq ih =>
    obtain ⟨p, cp⟩ := ih
    refine ⟨p, (h.mono hd hp hq).reaches_zero, ?_, ?_⟩
    · intro v r b he
      exact (cp.global v r b he).mono (HeightBudget.globalBound_mono he hp hq le_rfl)
    · intro S hS z hu ht
      exact (cp.error S hS z hu ht).mono (HeightBudget.localBound_mono hS hp hq le_rfl)
  | congr h e ih =>
    obtain ⟨p, cp⟩ := ih
    refine ⟨p, (h.congr e).reaches_zero, cp.global, ?_⟩
    intro S hS z hu ht
    rw [← e S hS]
    exact cp.error S hS z hu ht

namespace UniformBound

lemma atom (hw : 0 ≤ d) (p : LaurentMatrix X) (hm : EvaluatesTo m p f)
    (hy : HasGlobalBound m p P Q d) (hr : HasLocalBound m f P Q d) :
    UniformBound m f d P Q :=
  fun _ => .single hw ⟨hr, fun _ => ⟨p, hm, hy⟩⟩

lemma congr (h : UniformBound m f d P Q) (e : ∀ S, m.good S → f S = g S) :
    UniformBound m g d P Q :=
  fun cut => (h cut).congr e

lemma mono (h : UniformBound m f d P Q) (hd : d' ≤ d) (hP : P ≤ P') (hQ : Q ≤ Q') :
    UniformBound m f d' P' Q' :=
  fun cut => (h cut).mono hd hP hQ

lemma add (h : UniformBound m f d P Q) (k : UniformBound m g d P Q) :
    UniformBound m (fun S => f S + g S) d (P+1) Q :=
  fun cut => (h cut).add (k cut)

lemma mul (h : UniformBound m f d P Q) (k : UniformBound m g d' P' Q') :
    UniformBound m (fun S => f S * g S) (d+d') (P+P') (Q+Q') :=
  fun cut => (h cut).mul (k cut)

lemma reaches (h : UniformBound m f d P Q) : HasLocalBound m f P Q d :=
  (h 0).reaches

lemma clip (h : UniformBound m f d P Q) (cut : ℝ) :
    ∃ p, TruncationBound m cut p f P Q :=
  (h cut).clip

lemma zero : UniformBound m (fun _ => (0 : ComplexMatrix X)) d P Q := by
  refine mono ?_ (le_max_right 0 d) le_rfl le_rfl
  exact atom (le_max_left ..) 0 (fun _ _ _ _ _ => Laurent.run_zero ..)
    (fun _ _ _ _ => .zero) (fun _ _ => .zero)

lemma one : UniformBound m (fun _ => (1 : ComplexMatrix X)) 0 0 0 := by
  refine atom le_rfl 1 (fun _ _ _ _ _ => Laurent.run_one ..) ?_ ?_
  · intro _ _ _ _
    simp [HeightBudget.globalBound, affineBudget]
    exact .one
  · intro _ _
    simp [HeightBudget.localBound, affineBudget]
    exact .one

lemma neg (h : UniformBound m f d P Q) : UniformBound m (fun S => -f S) d P Q := by
  have t : UniformBound m (fun _ => (-1 : ComplexMatrix X)) 0 0 0 := by
    refine atom le_rfl (-1) ?_ ?_ ?_
    · intro _ _ _ _ _
      rw [Laurent.run_neg, Laurent.run_one]
    · intro _ _ _ _
      simp [HeightBudget.globalBound, affineBudget]
      exact .neg .one
    · intro _ _
      simp [HeightBudget.localBound, affineBudget]
      exact .neg .one
  simpa using t.mul h

lemma sub (h : UniformBound m f d P Q) (k : UniformBound m g d P Q) :
    UniformBound m (fun S => f S - g S) d (P+1) Q := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Shot → ComplexMatrix X}
    (h : ∀ i ∈ s, UniformBound m (f i) d P Q) :
    UniformBound m (fun S => ∑ i ∈ s, f i S) d (P+s.card) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact add ((h i (by simp)).mono le_rfl
        (le_add_of_nonneg_right (Nat.cast_nonneg _)) le_rfl)
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end UniformBound

variable {F G : Shot → ℂ}

lemma ScalarBound.tape (h : ScalarBound m F d P Q) :
    UniformBound m (fun S => F S • (1 : ComplexMatrix X)) d P Q :=
  h X

lemma UniformBound.smul (h : UniformBound m f d P Q) (k : ScalarBound m F d' P' Q') :
    UniformBound m (fun S => F S • f S) (d'+d) (P'+P) (Q'+Q) :=
  (k.tape.mul h).congr fun S _ => by rw [smul_mul_assoc, one_mul]

namespace ScalarBound

lemma congr (h : ScalarBound m F d P Q) (e : ∀ S, m.good S → F S = G S) :
    ScalarBound m G d P Q :=
  fun X _ _ => (h X).congr fun S hS => by rw [e S hS]

lemma mono (h : ScalarBound m F d P Q) (hd : d' ≤ d) (hP : P ≤ P') (hQ : Q ≤ Q') :
    ScalarBound m F d' P' Q' :=
  fun X _ _ => (h X).mono hd hP hQ

lemma zero : ScalarBound m (fun _ => 0) d P Q := by
  intro X _ _
  simp only [zero_smul]
  exact .zero

lemma one : ScalarBound m (fun _ => 1) 0 0 0 := by
  intro X _ _
  simp only [one_smul]
  exact .one

lemma neg (h : ScalarBound m F d P Q) : ScalarBound m (fun S => -F S) d P Q := by
  intro X _ _
  simp only [neg_smul]
  exact h.tape.neg

lemma add (h : ScalarBound m F d P Q) (k : ScalarBound m G d P Q) :
    ScalarBound m (fun S => F S + G S) d (P+1) Q := by
  intro X _ _
  simp only [add_smul]
  exact h.tape.add k.tape

lemma sub (h : ScalarBound m F d P Q) (k : ScalarBound m G d P Q) :
    ScalarBound m (fun S => F S - G S) d (P+1) Q := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : ScalarBound m F d P Q) (k : ScalarBound m G d' P' Q') :
    ScalarBound m (fun S => F S * G S) (d+d') (P+P') (Q+Q') := by
  intro X _ _
  simp only [mul_smul]
  exact k.tape.smul h

lemma pow (h : ScalarBound m F d P Q) (n : ℕ) :
    ScalarBound m (fun S => F S ^ n) (n*d) (n*P) (n*Q) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact .one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Shot → ℂ}
    (h : ∀ i ∈ s, ScalarBound m (f i) d P Q) :
    ScalarBound m (fun S => ∑ i ∈ s, f i S) d (P+s.card) Q := by
  intro X _ _
  simp only [Finset.sum_smul]
  exact UniformBound.sum fun i hi => (h i hi).tape

lemma prod {ι : Type*} {s : Finset ι} {f : ι → Shot → ℂ}
    {d P Q : ι → ℝ} (h : ∀ i ∈ s, ScalarBound m (f i) (d i) (P i) (Q i)) :
    ScalarBound m (fun S => ∏ i ∈ s, f i S)
      (∑ i ∈ s, d i) (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact .one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma reaches (h : ScalarBound m F d P Q) (hS : m.good S) :
    S.v.abv (F S) ≤ Real.exp (m.localBound S P Q d) := by
  simpa using ((h Unit).reaches S hS).entry () ()

lemma scalar_reaches
    (hr : ∀ S, m.good S → S.v.abv (F S) ≤ Real.exp (m.localBound S P Q d)) :
    HasLocalBound m (fun S => F S • (1 : ComplexMatrix X)) P Q d := by
  intro S hS
  rw [← add_zero (m.localBound ..)]
  exact .smul .one (hr S hS)

lemma atom (hw : 0 ≤ d) (p : Laurent MetricComparison.Key)
    (hm : ∀ S, m.good S → ∀ z : MetricComparison.Key → ℂˣ, (z .u : ℂ) = S.u → (z .t : ℂ) = S.y →
      Laurent.eval S.σ z p = F S)
    (hy : ∀ v r b, m.env v r b → ∀ z : MetricComparison.Key → ℂˣ, (∀ i, v.abv (z i) = 1) →
      v.abv (Laurent.eval (.id ℂ) z p) ≤ Real.exp (m.globalBound r b P Q d))
    (hr : ∀ S, m.good S → S.v.abv (F S) ≤ Real.exp (m.localBound S P Q d)) :
    ScalarBound m F d P Q := by
  intro X _ _
  refine UniformBound.atom hw (p • (1 : LaurentMatrix X)) ?_ ?_ (scalar_reaches hr)
  · intro S hS z hu ht
    rw [Laurent.run_smul, Laurent.run_one, hm S hS z hu ht]
  · intro v r b he z hz
    rw [Laurent.run_smul, Laurent.run_one, ← add_zero (m.globalBound ..)]
    exact .smul .one (hy v r b he z hz)

lemma const (x : ℂ)
    (h : ∀ v r b, m.env v r b → v.abv x ≤ Real.exp (affineBudget r b P Q)) :
    ScalarBound m (fun S => S.σ x) 0 P Q := by
  refine atom le_rfl (Laurent.C x) (fun _ _ _ _ _ => Laurent.eval_C ..) ?_ ?_
  · intro v r b he z _
    rw [Laurent.eval_C]
    simpa [HeightBudget.globalBound] using h v r b he
  · intro S hS
    simpa [S.map_abv, HeightBudget.localBound] using h _ _ _ (m.shot hS)

/-! ## Geometric summation

Finite sums by backwards induction; infinite sums by splitting,
varying with the cut, with tail treated as a blackbox atom.
-/

open Filter Topology

variable {f : ℕ → Shot → ℂ} {n : ℕ}

lemma geom (h : ∀ i, i < n → ScalarBound m (f i) d (P-i) Q) :
    ScalarBound m (fun S => ∑ i ∈ Finset.range n, f i S) d (P+1) Q := by
  induction n generalizing P f with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .zero
  | succ n ih =>
    simp only [Finset.sum_range_succ']
    refine add ?_ (by simpa using h 0 (by omega))
    rw [← sub_add_cancel P 1]
    exact ih fun i hi => by
      rw [show P - 1 - i = P - (↑(i+1 : ℕ) : ℝ) by push_cast; ring]
      exact h (i+1) (by omega)

lemma geom_inf (h : ∀ i, ScalarBound m (f i) i (P-i) Q)
    (lim : ∀ S, m.good S → Tendsto
      (fun n => S.v.abv ((∑ i ∈ Finset.range n, f i S) - F S)) atTop (𝓝 0)) :
    ScalarBound m F 0 (P+2) Q := by
  intro X _ _ cut
  obtain ⟨n, hn⟩ := exists_nat_gt cut
  let g (S) := ∑ i ∈ Finset.range n, f i S
  have g₁ : ScalarBound m g 0 (P+1) Q :=
    geom fun i _ => (h i).mono (Nat.cast_nonneg _) le_rfl le_rfl
  have g₂ : BoundAtCutoff m cut (fun S => (F S - g S) • (1 : ComplexMatrix X)) n (P+1) Q := by
    refine .single (Nat.cast_nonneg n) ⟨scalar_reaches ?_, fun hc => (hn.asymm hc).elim⟩
    intro S hS
    rw [← zero_add (Real.exp _)]
    apply ge_of_tendsto ((lim S hS).add_const _)
    filter_upwards [eventually_ge_atTop n] with j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    apply (S.v.abv.sub_le (F S) (∑ i ∈ Finset.range (n+k), f i S) _).trans
    apply add_le_add
    · rw [← S.v.abv.map_neg, neg_sub]
    rw [Finset.sum_range_add]
    rw [add_sub_cancel_left]
    exact (geom fun i _ => (h (n+i)).mono (by simp) (by simp) le_rfl).reaches hS
  rw [show P + 2 = P + 1 + 1 by ring]
  refine ((g₁ X cut).add (g₂.mono (Nat.cast_nonneg n) le_rfl le_rfl)).congr ?_
  intro S _
  rw [← add_smul, add_sub_cancel]

lemma geom_inf_blocks {N : ℕ} [NeZero N]
    (h : ∀ i, ScalarBound m (f i) (i/N) (P-i/N) Q)
    (lim : ∀ S, m.good S → Tendsto
      (fun n => S.v.abv ((∑ i ∈ Finset.range n, f i S) - F S)) atTop (𝓝 0)) :
    ScalarBound m F 0 (P+N+2) Q := by
  have hN := NeZero.pos N
  refine geom_inf (f := fun j S => ∑ i ∈ Finset.range N, f (j*N+i) S) ?_ ?_
  · intro j
    rw [show P+N-j = P-j + ↑(Finset.range N).card by rw [Finset.card_range]; ring]
    apply sum
    intro i _
    have le : (j : ℝ) ≤ (↑(j*N+i) : ℝ) / N := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.le_add_right _ _
    exact (h (j*N+i)).mono le (by gcongr) le_rfl
  · intro S hS
    have tn : Tendsto (fun n => n*N) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hN) tendsto_id
    have eq (n : ℕ) :
        ∑ i ∈ Finset.range (n*N), f i S =
          ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range N, f (j*N+i) S := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    simp_rw [← eq]
    exact (lim S hS).comp tn

end ScalarBound
end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
