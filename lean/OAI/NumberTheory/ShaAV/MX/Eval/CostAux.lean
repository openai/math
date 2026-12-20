module

public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI
public import OAI.NumberTheory.ShaAV.MX.RI.Short

/-!
# Cost bookkeeping

Conversion from `Short` to global cost, and combination of estimates
for the center matrix and all coefficients.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets Real Classical Filter

variable {ι κ : Type}

lemma cost_of_short {A : Matrix ι κ ℂ} {K : Amb} {S : Set Nat.Primes} {a : ℝ}
    (hS : S.Finite) (ha : 0 ≤ a) (h : ∀ i j, Short K S a (A i j)) :
    Raw.Cost A (((S.ncard : ℝ) + 1) * a) := by
  let f (p : Nat.Primes) := if p ∈ S then a else 0
  refine ⟨wbase a f, .wbase _ ?_, ?_, ?_, ?_⟩
  · filter_upwards [hS.eventually_cofinite_notMem] with p hp using if_neg hp
  · rintro (_ | _)
    · exact ha
    · change 0 ≤ f _
      unfold f
      split <;> positivity
  · rw [asum_wbase a hS.toFinset]
    · rw [Finset.sum_congr rfl (g := fun _ => a)
        (fun p hp => if_pos (hS.mem_toFinset.mp hp)), Finset.sum_const, nsmul_eq_mul,
        Set.ncard_eq_toFinset_card S hS]
      exact le_of_eq (by ring)
    · exact fun _ hp => if_neg (mt hS.mem_toFinset.mpr hp)
  · intro w i j
    cases w with
    | inf => exact (h i j).bound _
    | @fin p e =>
      change _ ≤ exp (f p)
      unfold f
      split
      · exact (h i j).bound _
      · rw [exp_zero]
        exact (h i j).integral _ ‹_›

/-- Center cost and series cost. -/
def BothCosts (A : Matrix ι κ (PowerSeries ℂ)) (J a b : ℝ) (s : World → ℝ) : Prop :=
  Raw.Cost (A.map PowerSeries.constantCoeff) (a + J * b) ∧
    ∀ j : ℕ, 0 < j → Raw.SlopedCost j s A ((a + J * b) / j + b)

lemma bothCosts_of_bound {A : Matrix ι κ (PowerSeries ℂ)}
    {r s : World → ℝ} {J a b : ℝ} (hJ : 0 ≤ J)
    (fr : WFinite r) (nr : ∀ w, 0 ≤ r w) (ar : asum r ≤ a)
    (fs : WFinite s) (ns : ∀ w, 0 ≤ s w) (as' : asum s ≤ b)
    (h : ∀ w x y n, w.v (PowerSeries.coeff n (A x y)) ≤
      exp (r w + (J + n) * s w)) :
    BothCosts A J a b s := by
  let t := fun w => r w + J * s w
  have ft : WFinite t := fr.add (fs.const_mul _)
  have nt : ∀ w, 0 ≤ t w := fun _ => add_nonneg (nr _) (mul_nonneg hJ (ns _))
  have ht : asum t ≤ a + J * b := by
    rw [asum_add, asum_const_mul]
    exact add_le_add ar (mul_le_mul_of_nonneg_left as' hJ)
  constructor
  · refine ⟨t, ft, nt, ht, fun w x y => ?_⟩
    simpa [t] using h w x y 0
  · intro j hj
    have hpos : 0 ≤ (j : ℝ)⁻¹ := by positivity
    refine ⟨fs, ns, fun w => (j : ℝ)⁻¹ * t w, ft.const_mul _,
      fun w => mul_nonneg hpos (nt w), ?_, ?_⟩
    · rw [asum_const_mul, div_eq_inv_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ht hpos) as'
    · intro w x y n
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (j : ℝ) ≠ 0), one_mul]
      simpa only [t, add_mul, add_assoc] using h w x y n

end SAV.MX

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Real

variable {ι κ : Type} {a b : ℝ}

lemma Cost.mono {A : Matrix ι κ ℂ} (ha : Cost A a) (h : a ≤ b) :
    Cost A b := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := ha
  exact ⟨f,h₁,h₂,h₃.trans h,h₄⟩

variable {A : Matrix ι κ (PowerSeries ℂ)} {j : ℕ} {s : World → ℝ}

lemma SeriesCost.mono (ha : SeriesCost j A a) (h : a ≤ b) :
    SeriesCost j A b := by
  obtain ⟨f,h₁,h₂,h₃,h₄⟩ := ha
  exact ⟨f,h₁,h₂,h₃.trans h,h₄⟩

lemma SlopedCost.mono (ha : SlopedCost j s A a) (h : a ≤ b) :
    SlopedCost j s A b := by
  obtain ⟨hs,ns,f,h₁,h₂,h₃,h₄⟩ := ha
  exact ⟨hs,ns,f,h₁,h₂,h₃.trans h,h₄⟩

lemma SlopedCost.series (h : SlopedCost j s A a) : SeriesCost j A a := by
  obtain ⟨hs,ns,f,hf,nf,hb,hA⟩ := h
  refine ⟨_, hf.add hs, fun w => add_nonneg (nf w) (ns w), by rwa [asum_add], ?_⟩
  intro w x y n
  refine (hA w x y n).trans (exp_le_exp.mpr ?_)
  rw [add_mul]
  gcongr
  · exact le_add_of_nonneg_right (ns w)
  · exact le_add_of_nonneg_left (nf w)

end OAI.NumberTheory.ShaFiniteness.Jets.Raw
