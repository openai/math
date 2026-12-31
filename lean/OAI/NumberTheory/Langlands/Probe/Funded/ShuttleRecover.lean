module

public import OAI.NumberTheory.Langlands.Probe.Gauge
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.D

/-!
# Low phase recovery in the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

open Filter Topology

variable {ι : Type} [Fintype ι] {C A : TriCat.{0}}
variable {d : ι → ℕ} {Γ : (ι → ℚ) → C ⥤ A} {P : Price A} {V : Price C}
variable {B : Gauge ι} {z : ι → ℂ}

lemma Funded.vanish (h : Funded d B Γ P V z)
    (X : ℕ → C) (x : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (small : ∀ t : ι → ℚ, (∀ i, |(t i : ℝ)-x i| < r) →
      ∀ p, Tendsto (fun n => P.mass (P.lower p ((Γ t).obj (X n)))) atTop (𝓝 0))
    (p : ℝ) : Tendsto (fun n => V.r p (X n)) atTop (𝓝 0) := by
  have s := tendsto_finsetSum (B.tests z x r 1)
    (fun t ht => small t (h.near x hr zero_lt_one t ht) (p+1+(left d z x+1)))
  rw [Finset.sum_const_zero] at s
  have u := s.const_mul (B.recover z x r 1)
  rw [mul_zero] at u
  refine squeeze_zero (fun _ => V.r_nonneg ..) (fun n => ?_) u
  refine le_trans ?_ (h.recover_lower x hr zero_lt_one (X n) (p+1+(left d z x+1))
    (Finset.sum_nonneg (fun _ _ => P.mass_nonneg _)) (fun t ht => ?_))
  · rw [add_sub_cancel_right]
    refine (((le_abs_self _).trans (abs_turnIm_le ..)).trans (V.norm_Z_le_mass _)).trans ?_
    rw [V.mass_piece (by linarith)]
    exact sub_le_self _ (V.mass_nonneg _)
  · exact Finset.single_le_sum (fun c _ =>
      P.mass_nonneg (P.lower (p+1+(left d z x+1)) ((Γ c).obj (X n)))) ht

end OAI.NumberTheory.Langlands.Probe
