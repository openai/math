module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-! Noise bounds on a farm. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Farm

open ArithmeticGeometry.Langlands

variable (f : Farm P U)

lemma mass : ∀ᶠ i in U.f, Noise.mass P.K (f i).k ≤ (f i).M ^ 101 := by
  let c := (absDegree P.K : ℝ) * Real.log (resChar P.K).val
  filter_upwards [f.lim_M.eventually (eventually_ge_atTop c)] with i hi
  rw [Noise.mass, Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Station.k_eq, mul_assoc, pow_succ _ 100]
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg (Nat.cast_nonneg _) _)

lemma nontrivial : ∀ᶠ i in U.f, Nontrivial (f i).W := by
  filter_upwards [f.lim_k.eventually (eventually_gt_atTop 0)] with i hi
  apply Fintype.one_lt_card_iff_nontrivial.mp
  change 1 < Fintype.card (Word P.K (f i).k)
  rw [Word.card]
  exact one_lt_pow₀ (resChar P.K).prop.one_lt (mul_pos hi (absDegree_pos P.K)).ne'

lemma level (n : ℕ) : ∀ᶠ i in U.f, ∀ j : ℕ, j ≤ n → Noise.Level (f i).k j := by
  have lim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp
    (tendsto_natCast_atTop_atTop.comp f.lim_k)
  filter_upwards [lim.eventually (eventually_ge_atTop (n : ℝ))] with i hi j hj
    using (Nat.cast_le.mpr hj).trans hi

end Farm

theorem habitat [Noise.Thermal] [Noise.ScalarPrices] : Habitat where
  healthy {I U P f} h := by
    refine ⟨h, ?_⟩
    filter_upwards [h.often, f.large, f.ready, f.noise 0, f.fee, f.level 3,
      f.nontrivial, f.mass, f.lim_M.eventually (eventually_ge_atTop (P.d : ℝ)),
      f.lim_eta.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 0.1))]
      with _ fi l r g p j nt m d η using ⟨fi, l, r, g, p, j, nt, m, d, η⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
