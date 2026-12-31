module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative
public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Order.Hom.BoundedLattice
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseRank
import OAI.NumberTheory.Langlands.GaussianPair.Chernoff
import Mathlib.Tactic.LinearCombination

/-!
# Sparse rank estimate

If each ordinary center can see its competitors with an economical negative test,
the residue cuts above threshold are nearly direct. There may also be two exceptional
centers, separated from one another just by velocity distance.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Filter Real
open scoped Topology

variable {I L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

section
variable {F : I → Score L} {v cov : I → ℝ} {G : Score L}
  {r E m γ C w b : ℝ}

private theorem insert_scratch
    (hr : 0 ≤ r) (hg : 0 < γ) (hC : γ ≤ C)
    (hm : 0 ≤ m) (hm' : m * C ≤ γ^2 / 2000)
    (hv : ∀ j, r * v j ≤ E + m) (hw : r * w ≤ E + C)
    (hb : b ≤ -E + C)
    (gp : ∀ j, GaussianPair ((F j).pairLaw G) (v j) w (cov j))
    (s : Finset I) (i : I) (hi : i ∉ s)
    (lo : r * cov i ≤ b) (high : ∀ j, j ≠ i → b + γ ≤ r * cov j)
    (x : I → L) (hx : ∀ j, x j ≤ (F j).ge (E - m)) :
    rk (x i ⊓ s.sup x) ≤ (s.card + 1 : ℝ) * exp (-r*(E/2 + m)) := by
  let c := b + γ/2
  have hc : c ≤ -E + C + γ/2 := add_le_add_left hb _
  have bounds (j : I) :
      (j = i → rk (x j ⊓ G.ge c) ≤ exp (-r*(E/2+m))) ∧
      (j ≠ i → gap (x j) (G.ge c) ≤ exp (-r*(E/2+m))) := by
    obtain ⟨t, ht, hp, hn, he⟩ := sparse_test_exp (cov := r * cov j)
      hg hC hm hm' hc (hv j) hw (j = i)
      (by rintro rfl; dsimp [c]; linarith)
      (by intro h; dsimp [c]; linarith [high j h])
    have hu := mul_nonneg hr ht
    constructor
    · intro h
      refine (rk_mono (inf_le_inf (hx j) le_rfl)).trans ?_
      refine ((gp j).chernoff_inf _ _ hu (mul_nonneg hr (hp h))).trans ?_
      rw [exp_le_exp]
      linear_combination r * he
    · intro h
      refine (gap_mono_left (hx j) _).trans ?_
      refine ((gp j).chernoff_gap _ _ hu (mul_nonpos_of_nonneg_of_nonpos hr (hn h))).trans ?_
      rw [exp_le_exp]
      linear_combination r * he
  exact sparse_rank_cut ((bounds i).1 rfl) (fun j hj => (bounds j).2 (by rintro rfl; contradiction))

end

universe u

variable {K : LabelKit} {G : Geo K} {A : Lab K}
  {r E m : ℝ} {o : State G A} {y : I → ℝ → State G A}

/-- Sparse rank given Gaussian residue readings for y (including after scratch extension).
F are the log scores; variances v are not charged. The covariance hypotheses are the
short-time squared-dist and first variation formulas. -/
public theorem Negative.sparse (h : Negative r E m o y) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (F : I → Score L) (v : I → ℝ) (hv : ∀ i, r * v i ≤ E + m)
    (pairs : ∀ i j, ∃ c, GaussianPair ((F i).pairLaw (F j)) (v i) (v j) c ∧
      Tendsto (fun t => dist (y i t) (y j t)^2 / t^2) (𝓝[>] 0) (𝓝 (v i + v j - 2*c)))
    (scratch : ∀ z : Thorn G A, ∃ (U : Type u) (_ : CompleteLattice U)
      (_ : Ranked U) (_ : CutOK U) (e : BoundedLatticeHom L U),
      (∀ X, rk (e X) = rk X) ∧ ∃ g : Score U, ∀ i, ∃ (f : Score U) (c : ℝ),
        (∀ t, e ((F i).ge t) = f.ge t) ∧
        GaussianPair (f.pairLaw g) (v i) (z.energy o) c ∧
        Tendsto (fun t => z.pulse o (y i t) / t) (𝓝[>] 0) (𝓝 c))
    (x : I → L) (hx : ∀ i, x i ≤ (F i).ge (E-m)) (s : Finset I) :
    ∑ i ∈ s, rk (x i) - rk (s.sup x) ≤ (s.card : ℝ)^2 * exp (-r*(E/2+m)) := by
  obtain ⟨C, γ, ok, hg, hC, hm', trip, ordinary, bad⟩ := h
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine sparse_rank_defect (CutOK.rk_bot) ok trip x (exp_pos _).le ?_ ?_ s
  · intro i j hi hj hij
    obtain ⟨c, gp, lim⟩ := pairs i j
    have lb : γ ≤ r * (v i + v j - 2*c) := by
      apply ge_of_tendsto (lim.const_mul r)
      filter_upwards [pos, bad i j hi hj hij] with t ht e
      rwa [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ht), mul_comm γ]
    have bound := sparse_pair_exp (cov := r*c) hg hC hm' (hv i) (hv j) (by linarith)
    have ht : 0 ≤ r/2 := by positivity
    refine (rk_mono (inf_le_inf (hx i) (hx j))).trans ((gp.chernoff_inf _ _ ht ht).trans ?_)
    rw [exp_le_exp]
    linear_combination r * bound
  · intro s i hi ho
    obtain ⟨z, b, hb, hz, lo, high⟩ := ordinary i ho
    obtain ⟨U, _, _, _, e, he, g, h⟩ := scratch z
    choose f cov ee gp lim using h
    rw [← he, map_inf e, map_finset_sup]
    refine insert_scratch hr hg hC hm hm' hv hz hb gp s i hi ?_ ?_ (e ∘ x) ?_
    · apply le_of_tendsto ((lim i).const_mul r)
      filter_upwards [pos, lo] with t ht h
      rwa [← mul_div_assoc, div_le_iff₀' ht]
    · intro j h
      apply ge_of_tendsto ((lim j).const_mul r)
      filter_upwards [pos, high j h] with t ht h
      rwa [← mul_div_assoc, le_div_iff₀' ht]
    · intro j
      rw [← ee]
      exact OrderHomClass.monotone e (hx j)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
