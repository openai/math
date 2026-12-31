module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-!
# Probe schedule

The target rate at one label and finite place, in log-units, with slack.
Split into contribution `log q * portion` (portion varies by label under
marked toll), Hodge coefficient-place rate, and slack off good primes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {S : OpenSubgroup (AbsGal ℚ)}

section
variable (m : Modulation S)

/-- Portion of the finite bill per color, in contact-number units. -/
def portion (q : Nat.Primes) (g : S) : ℝ :=
  match m.toll q with
  | .ordinary c => c
  | .marked M => M.rent q + M.tax g

open Classical in
def slack (ε : ℝ) (q : Nat.Primes) : ℝ :=
  if m.toll q = .ordinary 0 then 0 else ε

def schedule (ℓ k : ℕ) (sharp : Bool) (ε : ℝ) (q : Nat.Primes) (g : S) : ℝ :=
  Real.log q.val * m.portion q g + (if q.val = ℓ then rate k sharp else 0) + m.slack ε q

lemma portion_ordinary {q c} (h : m.toll q = .ordinary c) (g : S) :
    m.portion q g = c := by rw [portion, h]

lemma portion_marked {q M} (h : m.toll q = .marked M) (g : S) :
    m.portion q g = M.rent q + M.tax g := by rw [portion, h]

lemma slack_zero {q} (h : m.toll q = .ordinary 0) (ε : ℝ) :
    m.slack ε q = 0 := by rw [slack, ite_eq_left h]

lemma slack_eq {q} (h : m.toll q ≠ .ordinary 0) (ε : ℝ) :
    m.slack ε q = ε := by rw [slack, ite_eq_right h]

end


section
variable {m : Modulation S} {ℓ : ℕ}

lemma Good.schedule_zero (h : m.Good ℓ) {q} (ht : m.toll q = .ordinary 0)
    (k : ℕ) (sharp : Bool) (ε : ℝ) (g : S) : m.schedule ℓ k sharp ε q g = 0 := by
  rw [schedule, ite_eq_right ((h.ordinary _ _ ht).zero rfl).2, m.portion_ordinary ht,
    m.slack_zero ht, Nat.cast_zero, mul_zero, add_zero, add_zero]

lemma Good.portion_lc (h : m.Good ℓ) (q : Nat.Primes) : IsLocallyConstant (m.portion q) := by
  cases ht : m.toll q with
  | ordinary c => exact .of_constant _ (fun x y => by simp [m.portion_ordinary ht])
  | marked M =>
    rw [show m.portion q = _ from funext (m.portion_marked ht)]
    exact (h.marked _ _ ht).tax_lc.comp (M.rent q + ·)

lemma Good.schedule_lc (h : m.Good ℓ) (k : ℕ) (sharp : Bool) (ε : ℝ) (q : Nat.Primes) :
    IsLocallyConstant (m.schedule ℓ k sharp ε q) := by
  exact (h.portion_lc q).comp fun t =>
    Real.log q.val * t + (if q.val = ℓ then rate k sharp else 0) + m.slack ε q

lemma Good.integral_portion (h : m.Good ℓ) (q : Nat.Primes) :
    (∫ g, m.b g ^ 2 * m.portion q g ∂haarProb S) = m.bill q := by
  cases ht : m.toll q with
  | ordinary c =>
    simp_rw [m.portion_ordinary ht]
    rw [m.bill_ordinary ht, integral_mul_const, mass]
  | marked M =>
    simp_rw [m.portion_marked ht, mul_add]
    rw [integral_add, m.bill_marked ht, integral_mul_const, mass, taxMass]
    · exact ((h.lc.continuous.pow 2).mul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · exact ((h.lc.continuous.pow 2).mul (h.marked _ _ ht).tax_lc.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)

lemma Good.integral_schedule (h : m.Good ℓ) (k : ℕ) (sharp : Bool) (ε : ℝ) (q : Nat.Primes) :
    (∫ g, m.b g ^ 2 * m.schedule ℓ k sharp ε q g ∂haarProb S) =
      Real.log q.val * m.bill q + m.mass *
        ((if q.val = ℓ then rate k sharp else 0) + m.slack ε q) := by
  let c := (if q.val = ℓ then rate k sharp else 0) + m.slack ε q
  have e g : m.b g ^ 2 * m.schedule ℓ k sharp ε q g =
      Real.log q.val * (m.b g ^ 2 * m.portion q g) + m.b g ^ 2 * c := by
    unfold schedule c; ring
  simp_rw [e]
  rw [integral_add, integral_const_mul, h.integral_portion, integral_mul_const, mass]
  · exact (continuous_const.mul ((h.lc.continuous.pow 2).mul
      (h.portion_lc q).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ((h.lc.continuous.pow 2).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)

end

section
variable (m : Modulation S)

/-- Number of places receiving slack. -/
def slackCount : ℕ := Set.ncard { q | m.toll q ≠ .ordinary 0 }

variable {s : Finset Nat.Primes}

lemma sum_slack (ε : ℝ) (hs : ∀ q, q ∉ s → m.toll q = .ordinary 0) :
    ∑ q ∈ s, m.slack ε q = (m.slackCount : ℝ) * ε := by
  classical
  have e : { q | m.toll q ≠ .ordinary 0 } =
      (s.filter (fun q => m.toll q ≠ .ordinary 0) : Set Nat.Primes) := by
    ext q
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact (and_iff_right_of_imp (fun h => by_contra fun hn => h (hs q hn))).symm
  rw [slackCount, e, Set.ncard_coe_finset, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  simp only [ne_eq, ite_not, slack]

variable {m} {ℓ : ℕ} [Fact ℓ.Prime]

lemma Good.sum_integral_schedule (h : m.Good ℓ) (k : ℕ) (sharp : Bool) (ε : ℝ)
    (hs : ∀ q, q ∉ s → m.toll q = .ordinary 0) :
    ∑ q ∈ s, (∫ g, m.b g ^ 2 * m.schedule ℓ k sharp ε q g ∂haarProb S) =
      m.total + m.mass * (rate k sharp + m.slackCount * ε) := by
  let p : Nat.Primes := ⟨ℓ, Fact.out⟩
  have hp : p ∈ s := by
    by_contra hn
    exact ((h.ordinary _ _ (hs _ hn)).zero rfl).2 rfl
  have e : (∑ q ∈ s, if q.val = ℓ then rate k sharp else 0) = rate k sharp := by
    rw [Finset.sum_eq_single_of_mem p hp]
    · rw [ite_eq_left (show p.val = ℓ from rfl)]
    · intro q _ hq
      rw [ite_eq_right (fun e => hq (Subtype.ext e))]
  have et : m.total = ∑ q ∈ s, Real.log q.val * m.bill q := by
    apply finsum_eq_sum_of_support_subset
    intro q hq
    by_contra hn
    exact hq (mul_eq_zero_of_right _ (m.bill_zero (hs q hn)))
  simp_rw [h.integral_schedule k sharp ε]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, e, m.sum_slack ε hs, et]

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation
