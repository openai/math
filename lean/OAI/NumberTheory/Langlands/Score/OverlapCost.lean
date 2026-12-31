module

public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-! Normalized costs: overlap bound and diagonals. -/

public section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

lemma nd2_squared_diagonals {F G H K : Score L}
    (hf : F.L2) (hg : G.L2) (hh : H.L2) (hk : K.L2) :
    F.nd2 H ^ 2 + G.nd2 K ^ 2 ≤
      F.nd2 G ^ 2 + G.nd2 H ^ 2 + H.nd2 K ^ 2 + K.nd2 F ^ 2 := by
  simp only [nd2_sq_eq, ← add_div]
  exact div_le_div_of_nonneg_right (CAT0.squared_diagonals
    (X := Score2 L) ⟨F,hf⟩ ⟨G,hg⟩ ⟨H,hh⟩ ⟨K,hk⟩) (rk_nonneg _)

variable {F G : Score L} {d : ℝ}

/-- If the scores overlap after shift d (the cut at t+d of each is
below the cut at t of the other), their joint law has pointwise cost ≤ d. -/
lemma overlap (h : ∀ t, F.ge (t+d) ≤ G.ge t) (h' : ∀ t, G.ge (t+d) ≤ F.ge t) :
    ∀ᵐ p ∂F.pairLaw G, |p.1 - p.2| ≤ d := by
  have a : F ≤ G.addConst d := by
    intro t
    simpa using h (t-d)
  have b : G ≤ F.addConst d := by
    intro t
    simpa using h' (t-d)
  have r := F.realizes_fst G
  have s := F.realizes_snd G
  rw [← law_pairGrid]
  filter_upwards [(r.le_iff (s.addConst d)).mp a, (s.le_iff (r.addConst d)).mp b]
    with p hp hp'
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr hp
  · exact sub_le_iff_le_add'.mpr hp'

lemma d1_le_of_overlap
    (h : ∀ t, F.ge (t+d) ≤ G.ge t) (h' : ∀ t, G.ge (t+d) ≤ F.ge t) :
    F.d1 G ≤ rk (⊤ : L) * d := by
  have hb := overlap h h'
  calc
    _ ≤ ∫ _p, d ∂F.pairLaw G := integral_mono_of_nonneg
      (.of_forall (fun _ => abs_nonneg _)) (integrable_const d) hb
    _ = _ := by simp

lemma d2_sq_le_of_overlap
    (h : ∀ t, F.ge (t+d) ≤ G.ge t) (h' : ∀ t, G.ge (t+d) ≤ F.ge t) :
    F.d2 G ^ 2 ≤ F.d1 G * d := by
  have hb := overlap h h'
  have hi : Integrable (fun p => |p.1 - p.2|) (F.pairLaw G) :=
    (integrable_const d).mono' (by fun_prop) (hb.mono fun p hp => by simpa using hp)
  rw [d2_sq_eq_integral, d1, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.mul_const d) ?_
  filter_upwards [hb] with p hp
  simpa [← pow_two] using mul_le_mul_of_nonneg_left hp (abs_nonneg (p.1 - p.2))

lemma nd2_le_of_overlap (hd : 0 ≤ d)
    (h : ∀ t, F.ge (t+d) ≤ G.ge t) (h' : ∀ t, G.ge (t+d) ≤ F.ge t) :
    F.nd2 G ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [nd2_sq_eq]
  rcases (rk_nonneg (⊤ : L)).eq_or_lt with e|e
  · rw [← e, div_zero]; exact sq_nonneg d
  rw [div_le_iff₀' e, sq d, ← mul_assoc]
  exact (d2_sq_le_of_overlap h h').trans (mul_le_mul_of_nonneg_right (d1_le_of_overlap h h') hd)

end OAI.NumberTheory.Langlands.Score
