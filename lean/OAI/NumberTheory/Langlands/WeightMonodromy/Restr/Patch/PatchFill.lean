module

public import OAI.NumberTheory.Langlands.Cluster
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Completing a matched pair on a fundamental period

Two profiles supported on (shifted) fundamental periods, occupying matching
parts, with exact cross-contact, are extended to such profiles occupying the
whole period at the same total row weight. We assume label pairs with the
requisite cross-contact are available for each row (used later thanks to
label homogeneity).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

namespace Patch

variable {G : Type*} {P : PhaseData G} {l b c : ℝ} {j : ℕ}
  {x y : StepProfile G}

/-- Availability of label pairs of exact cross-contact in each row. -/
def Stock (P : PhaseData G) (j : ℕ) (c : ℝ) : Prop :=
  ∀ r : P.Row, ∃ g h, P.row g = r ∧ P.row h = (P.step ^ j) r ∧
    (j = 0 → g ≠ h) ∧ P.cross j g h = c

/-- Pad `x` with complementary profile `z`, choosing labels via section `σ`. -/
private structure Pad (P : PhaseData G) (l b : ℝ) (x z : StepProfile G)
    (σ : P.Row → G) : Prop where
  veil : P.Veil l b z
  joined : P.Veil l b (x+z)
  full : P.Full b (x+z)
  apart : P.Apart x z
  raw (s r) : P.raw z s r =
    if s ∈ Set.Ico l (l+P.L) ∧ P.raw x s r = 0 then b else 0
  lab {s g} : z s g ≠ 0 → P.raw x s (P.row g) = 0 ∧ g = σ (P.row g)

private lemma turn (hx : P.Veil l b x) (hL : 0 < P.L) {s : ℝ}
    (hs : s ∈ Set.Ico l (l + P.L)) (r) :
    P.fold x s r = P.raw x s r :=
  (P.raw x).fold_of_short hL P.step (x.lump_support _ hx.interval) hs _

variable [Finite G]

private lemma exists_pad (hx : P.Veil l b x) (hL : 0 < P.L)
    (σ : P.Row → G) (hσ : ∀ r, P.row (σ r) = r) :
    ∃ z, Pad P l b x z σ := by
  classical
  let J := (Band.Ico l (l + P.L) \ (P.raw x).support.comap P.row).onLabels
    {g | g = σ (P.row g)}
  let z := J.profile b
  have lab {s g} (h : z s g ≠ 0) : P.raw x s (P.row g) = 0 ∧ g = σ (P.row g) := by
    have : (s,g) ∈ J := J.support_profile_le b h
    simp [J] at this
    exact ⟨this.1.2, this.2⟩
  have raw (s r) : P.raw z s r =
      if s ∈ Set.Ico l (l+P.L) ∧ P.raw x s r = 0 then b else 0 := by
    rw [P.raw_apply, tsum_eq_single (σ r)]
    · simp [z, hσ, J, hx.nonneg]
    · intro g hg
      split
      · next eq => exact by_contra fun h => hg ((lab h).2.trans (congrArg _ eq))
      · rfl
  have vz : P.Veil l b z := by
    refine ⟨hx.nonneg, (J.support_profile_le b).trans (fun _ h => h.1.1), ?_⟩
    intro s r
    rw [raw]
    split <;> simp
  have at_eq {s} (hs : s ∈ Set.Ico l (l+P.L)) (r) : P.raw (x + z) s r = b := by
    rw [P.raw_add, StepProfile.add_apply, raw]
    by_cases he : P.raw x s r = 0
    · simp [hs, he]
    · rw [ite_eq_right (mt And.right he), add_zero]
      exact (hx.flat ..).resolve_left he
  have vs : P.Veil l b (x + z) := by
    refine ⟨hx.nonneg, ?_, ?_⟩
    · rw [StepProfile.support_add]
      exact sup_le hx.interval vz.interval
    · intro s r
      by_cases hs : s ∈ Set.Ico l (l+P.L)
      · exact .inr (at_eq hs r)
      · rw [P.raw_add, StepProfile.add_apply, raw, ite_eq_right (mt And.left hs), add_zero]
        exact hx.flat ..
  refine ⟨z, vz, vs, ?_, ?_, raw, lab⟩
  · intro s r
    obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s l).exists
    rw [zsmul_eq_mul] at hi
    rw [← P.fold_period (x+z) s r i, turn vs hL hi]
    exact at_eq hi _
  · intro s r
    obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL s l).exists
    rw [zsmul_eq_mul] at hi
    rw [← P.fold_period x s r i, ← P.fold_period z s r i,
      turn hx hL hi, turn vz hL hi, raw]
    split
    · next h => exact .inl h.2
    · exact .inr rfl

omit [Finite G] in
private lemma contact_of_exact (he : P.Exact j c x y) :
    P.AtMatch j x y (fun g h => (j = 0 ∧ g = h) ∨ c ≤ P.cross j g h) :=
  fun _ _ _ h₁ h₂ h => .inr (he h₁ h₂ h).2.ge

private lemma active {s g} (h : x s g ≠ 0) : P.raw x s (P.row g) ≠ 0 :=
  ne_of_gt ((lt_of_le_of_ne (x.nonneg ..) (Ne.symm h)).trans_le (x.le_lump ..))

lemma complete (hL : 0 < P.L) (h : P.Cluster l j b c x y) (he : P.Exact j c x y)
    (stock : Stock P j c) :
    ∃ z w, P.Cluster l j b c z w ∧ P.Cluster l j b c (x+z) (y+w) ∧
      P.Exact j c (x+z) (y+w) ∧ P.Full b (x+z) ∧ P.Full b (y+w) ∧ P.Apart x z := by
  choose σ τ hσ hτ hne hc using stock
  obtain ⟨z, hz⟩ := exists_pad h.left hL σ hσ
  obtain ⟨w, hw⟩ := exists_pad h.right hL (fun r => τ ((P.step ^ j).symm r))
    (fun r => by rw [hτ, Equiv.apply_symm_apply])
  have eq (s r) : P.raw z s r = P.raw w (s + j * P.L) ((P.step ^ j) r) := by
    rw [hz.raw, hw.raw, ← h.equal, add_right_comm l _ P.L]
    simp only [Set.mem_Ico, add_le_add_iff_right, add_lt_add_iff_right]
  have ex : P.Exact j c z w := by
    intro s g k hg hk e
    rw [(hz.lab hg).2, (hw.lab hk).2, e, Equiv.symm_apply_apply]
    exact ⟨hne _, hc _⟩
  have all : P.Exact j c (x+z) (y+w) := by
    intro s g k hg hk e
    have hr := h.equal s (P.row g)
    rw [← e] at hr
    rw [StepProfile.add_apply] at hg hk
    by_cases zero : P.raw x s (P.row g) = 0
    · have hy := hr.symm.trans zero
      rw [not_not.mp (mt active (not_not.mpr zero)), zero_add] at hg
      rw [not_not.mp (mt active (not_not.mpr hy)), zero_add] at hk
      exact ex hg hk e
    · have hy : P.raw y _ _ ≠ 0 := hr ▸ zero
      have : z s g = 0 := by_contra fun h' => zero (hz.lab h').1
      have that : w (s + j * P.L) k = 0 := by_contra fun h' => hy (hw.lab h').1
      rw [this, add_zero] at hg
      rw [that, add_zero] at hk
      exact he hg hk e
  refine ⟨z, w, ⟨hz.veil, hw.veil, eq, h.nonneg, contact_of_exact ex⟩,
    ⟨hz.joined, hw.joined, ?_, h.nonneg, contact_of_exact all⟩, all, hz.full, hw.full, hz.apart⟩
  intro s r
  rw [P.raw_add, P.raw_add, StepProfile.add_apply, StepProfile.add_apply, h.equal, eq]

end Patch
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
