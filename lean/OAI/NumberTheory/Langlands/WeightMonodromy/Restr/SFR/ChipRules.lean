module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Chips
public import OAI.NumberTheory.Langlands.PhaseData.Uniform
import OAI.NumberTheory.Langlands.PhaseFold

/-!
Mask-side rules for subdivision: sheet refinement, full-period folds, collision pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {Y A : Type} {s : Site A Y}

namespace Chips

theorem sum_profile (J : Band Y) (w) :
    (∑ i, (part J i).profile w) = J.profile w := by
  ext t g
  rw [StepProfile.sum_apply]
  by_cases h : (t,g) ∈ J
  · have m := Band.mem_finset_sup.mp (show (t,g) ∈ Finset.univ.sup (part J) from
      (cover J).symm ▸ h)
    obtain ⟨i, _, hi⟩ := m
    rw [Fintype.sum_eq_single i]
    · simp [h, hi]
    · intro j ne
      simp [Band.disjoint_iff.mp (disj J ne.symm) hi]
  · have m (i) : (t,g) ∉ part J i := fun hi => h (le J i hi)
    simp [h, m]

variable {ι : Type} [Fintype ι]

abbrev Flatten (J : ι → Band Y) := Σ i, Index (J i)
def flat (J : ι → Band Y) (r : Flatten J) : Band Y := part (J r.1) r.2

theorem flat_sheet {J : ι → Band Y} (r : s.Regular) (h : s.Sheet J) :
    s.Sheet (flat J) := by
  obtain ⟨u, hu, f⟩ := h
  refine ⟨u, hu, fun t g => ?_⟩
  simpa only [Fintype.sum_sigma, flat, ← StepProfile.fold_sum _ _ r.pos, sum_profile]
    using f t g

theorem sum_mass [Finite Y] (J : Band Y) (w) :
    ∑ i, mass w (part J i) = mass w J := by
  rw [← mass_cover _ (disj J), cover]

theorem sum_cost [Finite Y] (J : Band Y) (w) :
    ∑ i, cost w (part J i) = cost w J := by
  rw [← cost_cover _ (disj J), cover]

theorem flat_mass [Finite Y] (J : ι → Band Y) (w) :
    (∑ r, mass w (flat J r)) = ∑ i, mass w (J i) := by
  simp only [Fintype.sum_sigma, flat, sum_mass]

theorem period_folds [Finite Y] {P : PhaseData Y} (hv : P.Valid) (he : P.e = 1)
    (hL : P.L = s.L) (c) {w} (hw : 0 ≤ w) :
    let list := fun i => (part (s.period c) i).profile w
    (Pairwise fun i j => P.Apart (list i) (list j)) ∧
      (∀ t z, P.fold (∑ i, list i) t z = w) := by
  have eq : s.period c = Band.Ico c (c + P.L) := by rw [hL]; rfl
  -- test a fold on a representative in this period
  have atPt (t : ℝ) (z : P.Row) :
      ∃ t' g, (t',g) ∈ s.period c ∧ ∀ J : Band Y, J ≤ s.period c →
        P.fold (J.profile w) t z = J.profile w t' g := by
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hv.L_pos t c).exists
    rw [zsmul_eq_mul] at hn
    have bj := hv.bijective_row he
    obtain ⟨g, hg⟩ := bj.surjective ((P.step ^ n) z)
    refine ⟨t + n*P.L, g, by rw [eq]; exact hn, fun J hj => ?_⟩
    rw [← P.fold_period _ t z n, PhaseData.fold, PhaseData.raw,
      StepProfile.fold_of_short _ hv.L_pos _ ?_ hn, ← hg]
    · exact StepProfile.lump_of_injective _ _ bj.injective _ _
    · exact StepProfile.lump_support _ _ ((J.support_profile_le w).trans (hj.trans eq.le))
  dsimp only
  constructor
  · intro i j ne t z
    obtain ⟨_, _, _, f⟩ := atPt t z
    rw [f _ (le _ i), f _ (le _ j)]
    exact StepProfile.disjoint_iff.mp (Band.disjoint_profile (disj _ ne) w w) _ _
  · intro t z
    obtain ⟨_, _, h, f⟩ := atPt t z
    rw [sum_profile, f _ le_rfl, Band.profile_apply, ite_eq_left h, max_eq_left hw]

end Chips

namespace Site.Pair

open Chips
variable {J K : Band Y}

private theorem shift_thin (h : Thin J) (t : ℝ) (e : Equiv.Perm Y) :
    Thin (J.shift t e) := by
  by_cases he : J.shift t e = ⊥
  · rw [he, Thin, Band.span_bot]
    norm_num
  have fits : J.shift t e ≤ Band.Ico (J.left + t) (J.right + t) := by
    refine Band.le_iff.mpr fun x g h => ?_
    obtain ⟨lo, hi⟩ := Band.mem_Ico.mp (J.le_hull (Band.mem_shift.mp h))
    exact ⟨le_sub_iff_add_le.mp lo, sub_lt_iff_lt_add.mp hi⟩
  unfold Thin Band.span at *
  linarith [Band.le_left he fits, Band.right_le he fits]

theorem aligned (hp : s.Pair J K) :
    ∃ K' : Index J → Band Y,
      Finset.univ.sup K' = K ∧
      ∀ i, K' i ≤ K ∧ K' i ≠ ⊥ ∧ Thin (K' i) ∧ s.Pair (part J i) (K' i) := by
  obtain ⟨b, hb, rfl⟩ := hp
  refine ⟨fun i => (part J i).shift _ _, ?_, fun i =>
    ⟨Band.shift_mono (le J i), ?_, shift_thin (thin J i) .., b, hb, rfl⟩⟩
  · ext t g
    simp only [Band.mem_finset_sup, Band.mem_shift]
    rw [← Band.mem_finset_sup, cover]
  · obtain ⟨t, g, hg⟩ := Band.exists_mem (ne J i)
    exact fun eq => Band.notMem_bot (eq.le (Band.unshift.mpr hg))

end Site.Pair

namespace Site.Regular

variable {J K : Band Y}

theorem ν_sub (r : s.Regular) (h : J ≤ K) (ne : J ≠ ⊥) : s.ν K ≤ s.ν J :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Band.le_left ne (h.trans K.le_hull)))
    r.pos.le

theorem high_sub (r : s.Regular) (h : J ≤ K) (ne : J ≠ ⊥) :
    Real.exp J.right * s.L ≤ Real.exp K.right * s.L :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Band.right_le ne (h.trans K.le_hull)))
    r.pos.le

theorem deep (r : s.Regular) {a b d j l h} (hj : 0 ≤ j) (hl : h ≤ l)
    (hc : b-a ≤ (l-h) * s.ν K)
    (hd : (j+l-h) * (Real.exp K.right * s.L) ≤ d-a) : b ≤ d := by
  have high : s.ν K ≤ Real.exp K.right * s.L :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_nonneg.mp K.span_nonneg)) r.pos.le
  exact (sub_le_sub_iff_right a).mp (hc.trans
    ((mul_le_mul (by linarith) high (r.ν_pos _).le (by linarith)).trans hd))

end Site.Regular
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
