module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula

/-!
# Expected upper bounds

The sample space has a normalized positive expectation on
logarithmically bounded functions. On samples and phases, an additive
system of expected upper bounds extends the bounds on the sample
marginal. These bounds suffice for the later selection argument.

The construction follows the cone argument in the complex product-formula
extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter

/-- The marginal law on samples. -/
structure ExpectationSpace (Ω : Type*) where
  loc : Ω → Place
  mean : (Ω → ℝ) →ₗ[ℝ] ℝ
  logBounded_one : LogBoundedOn loc (fun _ => 1)
  const_mean (c : ℝ) : mean (fun _ => c) = c
  nonneg {f} : LogBoundedOn loc f → (∀ x, 0 ≤ f x) → 0 ≤ mean f

variable {Ω : Type*}

open Classical

/-- Failure indicator: 0 when the test passes, 1 when it fails. -/
def failureIndicator (P : Prop) : ℝ := if P then 0 else 1

lemma failureIndicator_nonneg (P : Prop) : 0 ≤ failureIndicator P := by unfold failureIndicator; split <;> simp

lemma failureIndicator_le (P : Prop) : failureIndicator P ≤ 1 := by unfold failureIndicator; split <;> simp

lemma failureIndicator_and (P Q : Prop) : failureIndicator (P ∧ Q) ≤ failureIndicator P + failureIndicator Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [failureIndicator, *]

lemma failureIndicator_anti {P Q : Prop} (h : P → Q) : failureIndicator Q ≤ failureIndicator P := by
  by_cases p : P
  · simp [failureIndicator, p, h p]
  rw [show failureIndicator P = 1 from ite_eq_right p]
  exact failureIndicator_le _

lemma failureIndicator_not (P : Prop) : failureIndicator (¬ P) = 1 - failureIndicator P := by
  by_cases p : P <;> simp [failureIndicator, p]

lemma failureIndicator_not_mem {α : Type*} (s : Set α) (x : α) :
    failureIndicator (x ∉ s) = s.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ s <;> simp [failureIndicator, hx]

namespace ExpectationSpace
variable (p : ExpectationSpace Ω)

abbrev LogBounded : (Ω → ℝ) → Prop := LogBoundedOn p.loc

lemma logBounded_const (c : ℝ) : p.LogBounded (fun _ => c) := by
  simpa only [mul_one] using p.logBounded_one.const_mul c

lemma mono {f g} (hf : p.LogBounded f) (hg : p.LogBounded g) (h : ∀ x, f x ≤ g x) :
    p.mean f ≤ p.mean g := by
  rw [← sub_nonneg, ← mean_sub]
  exact p.nonneg (hg.sub hf) (fun x => sub_nonneg.mpr (h x))

lemma logBounded_failureIndicator (R : Ω → Prop) : p.LogBounded (fun x => failureIndicator (R x)) :=
  p.logBounded_one.mono (fun _ => failureIndicator_nonneg _) (fun _ => failureIndicator_le _)

/-- Probability of failure. -/
def failureProbability (R : Ω → Prop) : ℝ := p.mean (fun x => failureIndicator (R x))

lemma failureProbability_antitone {R S : Ω → Prop} (h : ∀ x, R x → S x) : p.failureProbability S ≤ p.failureProbability R :=
  p.mono (p.logBounded_failureIndicator _) (p.logBounded_failureIndicator _) (fun x => failureIndicator_anti (h x))

lemma failureProbability_true : p.failureProbability (fun _ => True) = 0 := by simp [failureProbability, failureIndicator, p.const_mean]

lemma failureProbability_not (R : Ω → Prop) : p.failureProbability (fun x => ¬ R x) = 1 - p.failureProbability R := by
  simp only [failureProbability, failureIndicator_not, mean_sub, p.const_mean]

lemma failureProbability_and_le_add (R S : Ω → Prop) :
    p.failureProbability (fun x => R x ∧ S x) ≤ p.failureProbability R + p.failureProbability S := by
  rw [failureProbability, failureProbability, failureProbability, ← mean_add]
  exact p.mono (p.logBounded_failureIndicator _) ((p.logBounded_failureIndicator R).add (p.logBounded_failureIndicator S)) (fun _ => failureIndicator_and ..)

lemma overlap (R S : Ω → Prop) (h : p.failureProbability S < p.failureProbability (fun x => ¬ R x)) :
    ∃ x, R x ∧ S x := by
  by_contra! ne
  exact h.not_ge (p.failureProbability_antitone (fun x s r => ne x r s))

end ExpectationSpace

/-- Additive expected upper bounds extending the expectation on samples. -/
structure ExpectedBounds (p : ExpectationSpace Ω) (Z : Type*) where
  bound : (Ω → Z → ℝ) → ℝ → Prop
  add {f g c d} : bound f c → bound g d → bound (fun x z => f x z + g x z) (c+d)
  mono {f g c d} : bound f c → (∀ x z, g x z ≤ f x z) → c ≤ d → bound g d
  marginal {f} : p.LogBounded f → bound (fun x _ => f x) (p.mean f)
  sound {f c} : bound f c → (∀ x z, 0 ≤ f x z) → 0 ≤ c

namespace ExpectedBounds

variable {p : ExpectationSpace Ω} {Z : Type*} (b : ExpectedBounds p Z)
  {f : Ω → Z → ℝ} {c : ℝ}

lemma const (r : ℝ) : b.bound (fun _ _ => r) r := by
  simpa only [p.const_mean] using b.marginal (p.logBounded_const r)

lemma mul_nat (h : b.bound f c) (n : ℕ) :
    b.bound (fun x z => n * f x z) (n * c) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact b.const _
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact b.add ih h

lemma lower (h : b.bound f c) {g} (hg : p.LogBounded g) (hgf : ∀ x z, g x ≤ f x z) :
    p.mean g ≤ c := by
  rw [← sub_nonneg, sub_eq_add_neg, ← mean_neg]
  exact b.sound (b.add h (b.marginal hg.neg)) (fun x z => sub_nonneg.mpr (hgf x z))

/-- The test has expected failure indicator at most `c`. -/
def HasFailureBound (R : Ω → Z → Prop) (c : ℝ) : Prop :=
  b.bound (fun x z => failureIndicator (R x z)) c

lemma hasFailureBound (R : Ω → Prop) : b.HasFailureBound (fun x _ => R x) (p.failureProbability R) :=
  b.marginal (p.logBounded_failureIndicator _)

lemma hasFailureBound_true : b.HasFailureBound (fun _ _ => True) 0 := by
  rw [← p.failureProbability_true]
  exact b.hasFailureBound _

namespace HasFailureBound

variable {b} {R S : Ω → Z → Prop} {d : ℝ}

lemma mono (h : b.HasFailureBound R c) (hle : c ≤ d) : b.HasFailureBound R d :=
  b.mono h (fun _ _ => le_rfl) hle

lemma and (h : b.HasFailureBound R c) (k : b.HasFailureBound S d) :
    b.HasFailureBound (fun x z => R x z ∧ S x z) (c+d) :=
  b.mono (b.add h k) (fun _ _ => failureIndicator_and ..) le_rfl

/-- If failure is cheap then it is rare that no phase works. -/
lemma failureProbability (h : b.HasFailureBound R c) : p.failureProbability (fun x => ∃ z, R x z) ≤ c :=
  b.lower h (p.logBounded_failureIndicator _) (fun _ z => failureIndicator_anti fun h => ⟨z, h⟩)

end HasFailureBound

/-- Take bounds that hold eventually (up to arbitrarily small slack). -/
def settle (bs : ℝ → ExpectedBounds p Z) : ExpectedBounds p Z where
  bound f c := ∀ δ : ℝ, 0 < δ → ∀ᶠ h in atTop, (bs h).bound f (c + δ)
  add hf hg δ hd := by
    filter_upwards [hf _ (half_pos hd), hg _ (half_pos hd)] with h ff gg
    exact (bs h).mono ((bs h).add ff gg) (fun _ _ => le_rfl)
      (by rw [add_add_add_comm, add_halves])
  mono hf hfg le δ hd :=
    (hf δ hd).mono (fun h hbound => (bs h).mono hbound hfg (by gcongr))
  marginal hf _ hd :=
    .of_forall fun h => (bs h).mono ((bs h).marginal hf) (fun _ _ => le_rfl)
      (le_add_of_nonneg_right hd.le)
  sound hf hn := by
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨h, hbound⟩ := (hf δ hd).exists
    exact (bs h).sound hbound hn

/-- Take bounds that can be scaled up arbitrarily with bounded loss.
This trick lets us rescale nonnegative-cost tests. -/
def cone : ExpectedBounds p Z where
  bound f c := ∃ d : ℝ, ∀ r : ℝ, 0 ≤ r → b.bound (fun x z => r * f x z) (r * c + d)
  add hf hg := by
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    refine ⟨d+e, fun r hr => ?_⟩
    simp only [mul_add]
    rw [add_add_add_comm]
    exact b.add (hd r hr) (he r hr)
  mono hf hfg le := by
    obtain ⟨d, hd⟩ := hf
    exact ⟨d, fun r hr => b.mono (hd r hr)
      (fun x z => mul_le_mul_of_nonneg_left (hfg x z) hr)
      (add_le_add (mul_le_mul_of_nonneg_left le hr) le_rfl)⟩
  marginal hf :=
    ⟨0, fun r _ => by rw [add_zero, ← mean_const_mul]; exact b.marginal (hf.const_mul r)⟩
  sound {f c} hf hn := by
    obtain ⟨d, hd⟩ := hf
    by_contra! neg
    obtain ⟨r, hr⟩ := exists_gt (max 0 (d / -c))
    have ⟨hr0, hr1⟩ := max_lt_iff.mp hr
    have e := b.sound (hd r hr0.le) (fun x z => mul_nonneg hr0.le (hn x z))
    rw [div_lt_iff₀ (neg_pos.mpr neg)] at hr1
    linarith only [e, hr1]

lemma cone_scale (h : b.bound f c) (hn : ∀ x z, 0 ≤ f x z)
    {a : ℝ} (ha : 0 ≤ a) :
    b.cone.bound (fun x z => a * f x z) (a*c) := by
  refine ⟨c, fun r hr => ?_⟩
  simp only [← mul_assoc]
  apply b.mono (b.mul_nat h ⌈r*a⌉₊)
  · exact fun x z => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hn x z)
  · simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg hr ha)).le (b.sound h hn)

end ExpectedBounds
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
