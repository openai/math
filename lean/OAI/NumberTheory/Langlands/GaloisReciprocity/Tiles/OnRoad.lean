module

public import OAI.ArithmeticGeometry.Langlands.Pack.Prime

/-!
# Picking the intermediate stops in band transfer

One continuous degree of freedom. Vary two placements linearly; averaging
the exceptional masses picks the parameter. Use a coarse integer mesh so
the affected windows are disjoint.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open ArithmeticGeometry.Langlands.Pack Finset

noncomputable section

/-- A safe transfer gap. -/
def OnRoad (T : ℝ) (E : Finset Nat.Primes) (g : ℝ) : Prop :=
  T/8 + 2 ≤ g ∧ g ≤ 3*T/4 - 2 ∧
  mass (E ∩ band (g-2) (g+2)) ≤ 4000 * mass E / T

variable (E : Finset Nat.Primes)

private def fee (g : ℝ) : ℝ := mass (E ∩ band (g-2) (g+2))

private lemma pos (p : Nat.Primes) : 0 ≤ PNT.primes.L p / p.val :=
  div_nonneg (show 0 ≤ Real.log (p.val : ℝ) from Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _)

private lemma cost (g : ℝ) : 0 ≤ fee E g :=
  sum_nonneg fun p _ => pos p

private lemma sum_le (n : ℕ) (g : ℕ → ℝ) (hg : ∀ i j, i < j → g i + 4 < g j) :
    ∑ i ∈ range n, fee E (g i) ≤ mass E := by
  let s i := E ∩ band (g i - 2) (g i + 2)
  have h : (range n : Set ℕ).PairwiseDisjoint s := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hp hp' => ?_
    have h₁ := mem_band.mp (mem_inter.mp hp).2
    have h₂ := mem_band.mp (mem_inter.mp hp').2
    rcases lt_or_gt_of_ne hij with e|e
    · linarith only [h₁.2,h₂.1,hg _ _ e]
    · linarith only [h₂.2,h₁.1,hg _ _ e]
  unfold fee mass
  rw [← sum_biUnion h]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => pos p)
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (mem_inter.mp hi).1

theorem exists_onRoad {T z : ℝ} (h : 200 ≤ T) (hz : 0 ≤ z) (hz' : z ≤ T) :
    ∃ a b : ℝ, OnRoad T E (b-a) ∧ OnRoad T E (1-a) ∧ OnRoad T E (0-a) ∧ OnRoad T E (b-(-z)) := by
  let n := ⌊T/1000⌋₊ + 1
  let a (i : ℕ) := -T/2 - 5*i
  let b (i : ℕ) := T/5 - 11*z/20 + 5*i
  have hs : ∑ i ∈ range n, (fee E (b i - a i) + fee E (1 - a i) +
      fee E (0 - a i) + fee E (b i - -z)) ≤ ∑ _i ∈ range n, 4000 * mass E / T := by
    have h₁ : 0 ≤ mass E := sum_nonneg fun p _ => pos p
    have h₂ : T/1000 ≤ n := by
      simp only [n,Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    simp only [sum_add_distrib]
    refine (add_le_add (add_le_add (add_le_add
      (sum_le E n _ ?_) (sum_le E n _ ?_)) (sum_le E n _ ?_)) (sum_le E n _ ?_)).trans ?_
    all_goals try
      intro i j hij
      have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      simp only [a,b]
      linarith only [this]
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < T)]
    linarith only [mul_le_mul_of_nonneg_right h₂ h₁]
  obtain ⟨i,hi,H⟩ := exists_le_of_sum_le ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩ hs
  have h₂ : (i:ℝ) ≤ T/1000 :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans (Nat.floor_le (by linarith))
  have h₃ := Nat.cast_nonneg (α := ℝ) i
  have h₄ := cost E (b i-a i)
  have h₅ := cost E (1-a i)
  have h₆ := cost E (0-a i)
  have h₇ := cost E (b i - -z)
  have done (g : ℝ) (l : T/8 + 2 ≤ g) (r : g ≤ 3*T/4 - 2)
      (f : fee E g ≤ 4000 * mass E / T) : OnRoad T E g := ⟨l,r,f⟩
  refine ⟨a i, b i, ?_, ?_, ?_, ?_⟩
  all_goals
    apply done
    · dsimp only [a,b]; linarith only [h,hz,hz',h₂,h₃]
    · dsimp only [a,b]; linarith only [h,hz,hz',h₂,h₃]
    · linarith only [H,h₄,h₅,h₆,h₇]

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
