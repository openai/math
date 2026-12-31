module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Feed
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.GaussianPair.Gaussian
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Generic pair surcharge for winding

For fresh-place charges bounded below via the generic pairing.
A simple negative-covariance bound suffices for high winding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {G : Type*} [Fintype G] {a : ℝ}

/-- The negative fresh surcharge, for a given fresh thermal
flag Y already at its actual scale. -/
def draft (l : ℝ) (u : G → Score2 L) (Y : Score2 L) : ℝ :=
  -((l / Nat.card G) * ∑ g, (u g).pair Y)

/-- A 1-Lipschitz age pays negative covariance bounded by the
straight flag. -/
theorem Motion.pair_ge (m : Motion a) (lip : LipschitzWith 1 m.age)
    (x y : Score2 L)
    (h : GaussianPair (x.pairLaw y) (x.pair x) (y.pair y) (x.pair y)) :
    min 0 (x.pair y) ≤ (m.run x).pair y := by
  have rx := (x.realizes_fst y.toScore).map m.age m.mono
  refine le_trans (h.min_cross_le _ m.mono lip) ?_
  rw [← Score.law_pairGrid]
  exact (rx.pair (x.realizes_snd y.toScore)).ge

theorem draft_scale (l : ℝ) (u : G → Score2 L) (Y : Score2 L)
    {t : ℝ} (ht : 0 ≤ t) :
    draft l u (Y.scale t) = t * draft l u Y := by
  simp only [draft, Score2.toScore_scale, Score.pair_scale _ _ ht,
    ← Finset.mul_sum]
  ring

theorem draft_high [Nonempty G] {l k τ : ℝ} (hl : 0 ≤ l) (le : l ≤ 1)
    (hk : 0 ≤ k) (ht : 0 ≤ τ)
    (m : Motion a) (lip : LipschitzWith 1 m.age)
    (x : G → Score2 L) (y : Score2 L)
    (hg : ∀ g, GaussianPair ((x g).pairLaw y)
      ((x g).pair (x g)) (y.pair y) ((x g).pair y))
    (h : ∀ g, -k ≤ (x g).pair y) :
    draft l (fun g => m.run (x g)) (y.scale τ) ≤ τ * k := by
  rw [draft_scale _ _ _ ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [draft, neg_le]
  calc
    _ ≤ l * (-k) := by rw [mul_neg, neg_le_neg_iff]; exact mul_le_of_le_one_left hk le
    _ = (l / Nat.card G) * ∑ _g : G, -k := by
      have : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← mul_assoc, div_mul_cancel₀ _ this.ne']
    _ ≤ _ := by
      gcongr
      exact (le_min (by simpa) (h _)).trans (m.pair_ge lip _ _ (hg _))

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
