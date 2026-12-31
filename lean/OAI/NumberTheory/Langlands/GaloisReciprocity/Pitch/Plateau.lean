module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.WeatherStep
public import OAI.NumberTheory.Langlands.UFrame.Strong

/-!
# Dyadic plateau selection

One center of octave scaling fair for every weather request.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {s : Scale}

namespace Scale

def choices (s : Scale) : Finset ℕ := Finset.Ico (s.m^65) (2*s.m^65)

lemma candidate_of_mem {j} (hj : j ∈ s.choices) : s.Candidate j :=
  ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩

lemma candidate_first (s : Scale) : s.Candidate (s.m^65) :=
  ⟨le_rfl, by omega⟩

lemma card_choices (s : Scale) : s.choices.card = s.m^65 := by
  rw [choices, Nat.card_Ico]
  omega

lemma Candidate.le {j} (hj : s.Candidate j) : s.m ≤ j :=
  le_trans (Nat.le_self_pow (by decide) _) hj.1

namespace Large
variable (h : s.Large)
include h
lemma choices_subset {k j} (hk : k < 2*s.m) (hj : j ∈ s.choices) :
    j+k ∈ Finset.Ico s.m (s.m^70) := by
  have hcast : (2*s.m^65 + 2*s.m : ℝ) ≤ s.m^70 := by
    change 2*s.M^65 + 2*s.M ≤ s.M^70
    linarith [h.grows 65 70, h.grows 1 65, h.pos]
  exact Finset.mem_Ico.mpr ⟨(candidate_of_mem hj).le.trans (Nat.le_add_right ..),
    lt_of_lt_of_le (Nat.add_lt_add (Finset.mem_Ico.mp hj).2 hk) (by exact_mod_cast hcast)⟩

lemma choices_nonempty : s.choices.Nonempty := by
  rw [← Finset.card_pos, card_choices]
  exact pow_pos h.one_nat _

end Large
end Scale

lemma Scale.Q_succ (s : Scale) (j : ℕ) : 2 * s.Q j = s.Q (j+1) := by
  unfold Scale.Q; rw [octave_succ]; ring

namespace Weather.Valid

variable {w : Weather} (hw : w.Valid s) (h : s.Large)
include hw h

private lemma tel :
    ∑ j ∈ Finset.Ico s.m (s.m^70), w.defect s w.root 0 (s.Q j) ≤ s.M^61 + 2 := by
  have telescopes :
      ∑ j ∈ Finset.Ico s.m (s.m^70), w.delta w.root 0 (s.Q j) ≤ s.M ^ 61 := by
    let f := fun j => w.price w.root 0 (s.Q j)
    simp only [delta, Scale.Q_succ]
    change ∑ j ∈ _, (f (j+1) - f j) ≤ _
    rw [Finset.sum_Ico_sub f (show s.m ≤ s.m^70 from Nat.le_self_pow (by decide) _)]
    exact le_trans (sub_le_self _ (hw.price_nonneg (h.oct_le_Q le_rfl))) hw.deep
  unfold defect
  rw [Finset.sum_add_distrib, Finset.sum_const]
  refine add_le_add telescopes ?_

  rw [nsmul_eq_mul, Nat.card_Ico, Scale.winterError, mul_one_div, ← mul_div_assoc,
    div_le_iff₀ (pow_pos h.pos _)]
  have card : ((s.m^70 - s.m : ℕ) : ℝ) ≤ s.M^70 := by
    unfold Scale.M; exact_mod_cast Nat.sub_le _ _
  linarith only [card, h.pow_mono (show 70 ≤ 100 by decide)]

lemma total :
    ∑ j ∈ s.choices, w.risk s j ≤ 2*s.M*(s.M^61 + 2) := by
  unfold risk
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _ ∈ Finset.range (2*s.m), (s.M^61 + 2))
  · apply Finset.sum_le_sum
    intro k hk
    rw [← Finset.sum_image (g := fun j => j+k) (f := fun j => w.defect s w.root 0 (s.Q j))
      (by intro _ _ _ _ hab; dsimp at hab; omega)]
    refine le_trans ?_ (hw.tel h)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro _ hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact h.choices_subset (Finset.mem_range.mp hk) hj
    · intro _ hj _
      exact hw.defect_nonneg h le_rfl hw.width _ (h.oct_le_Q (Finset.mem_Ico.mp hj).1)
  · simp [Scale.M, mul_add]

end Weather.Valid

theorem Scale.Large.plateau (h : s.Large) {K : Type} (g : Finset K) (w : K → Weather)
    (hw : ∀ k ∈ g, (w k).Valid s) (hg : g.card ≤ s.m) :
    ∃ j, s.Candidate j ∧ ∀ k ∈ g, (w k).Fair s j := by
  let f := fun j k => (w k).risk s j
  have nn (j) (hj : j ∈ s.choices) (k) (hk : k ∈ g) : 0 ≤ f j k := by
    exact (hw k hk).risk_nonneg h (Scale.candidate_of_mem hj).le
  have mean :
      ∑ j ∈ s.choices, ∑ k ∈ g, f j k ≤ ∑ _ ∈ s.choices, (8 / s.M^2 : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_const]
    apply le_trans (b := ∑ _ ∈ g, (2*s.M*(s.M^61 + 2) : ℝ))
    · apply Finset.sum_le_sum
      intro k hk
      exact (hw k hk).total h
    rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Scale.card_choices, Nat.cast_pow]
    change _ ≤ s.M^65 * _
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos h.pos _)]
    have size : (g.card : ℝ) ≤ s.M := by unfold Scale.M; exact_mod_cast hg
    apply le_trans (b := s.M * _ * s.M^2)
    · have := h.pos; gcongr
    · linarith only [h.grows 4 65, h.big 4]

  by_contra! bad
  apply mean.not_gt
  apply Finset.sum_lt_sum_of_nonempty h.choices_nonempty
  intro j hj
  obtain ⟨k,hk,hk'⟩ := bad j (Scale.candidate_of_mem hj)
  exact lt_of_lt_of_le (lt_of_not_ge hk')
    (Finset.single_le_sum (f := f j) (nn _ hj) hk)

open Filter
namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U)

theorem eventual_m_ge (n : ℕ) : ∀ᶠ i in U.f, n ≤ (s i).m := by
  have h := (huge_iff.mp s.huge n).le
  ultra at h
  filter_upwards [h] with i hi
  unfold Scale.M at hi; exact_mod_cast hi

/-- Pick one center simultaneously. -/
theorem plateau {K : Type} (w : K → I → Weather) (hu : U.Strong K)
    (hw : ∀ k, s.Valid (w k)) :
    ∃ j, s.Center j ∧ ∀ k, s.Fair j (w k) := by
  obtain ⟨g,hg,hg'⟩ := hu (fun i g =>
    ∃ j, (s i).Candidate j ∧ ∀ k ∈ g, (w k i).Fair (s i) j) (by
      intro g
      have hn : ∀ᶠ i in U.f, ∀ k ∈ g, (w k i).Valid (s i) := by
        apply (eventually_all_finset _).mpr
        intro k _
        exact hw k
      filter_upwards [hn, s.large, s.eventual_m_ge g.card] with i hni hi him
      exact hi.plateau g _ hni him)
  obtain ⟨j,hj⟩ := U.eventually_exists.mp hg
  exact ⟨j,hj.mono fun _ h => h.1, fun k =>
    (hj.and (hg' k)).mono fun _ h => h.1.2 k h.2⟩

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
