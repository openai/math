module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.RequestPhase
public import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Sheets at ordinary places

Ordinary sheets are apart and uniform after phase folding.
Also, pieces ensuing from subdivision are phase-apart.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request

variable {K P : GField} (r : Request K P) (v : r.V)
variable (ord : v ∈ r.world.ordinary)

local notation "F" => FinPlace.phaseData (r.place v)

include ord

private lemma onto : Function.Surjective (F).row :=
  ((r.place v).phaseData_valid.bijective_row (r.phase_e v ord)).2

private lemma chart {J : Band K.G} (hJ : r.world.Short J) (s) (z : (F).Row) :
    ∃ t g, ∀ (x : StepProfile K.G), x.support ≤ J → (F).fold x s z = x t g := by
  have hL := (r.place v).phaseData_valid.L_pos
  have hi : J ≤ Band.Ico J.left (J.left + (F).L) := by
    apply J.le_hull.trans (Band.Ico_mono le_rfl _)
    exact sub_le_iff_le_add'.mp (le_trans hJ (r.phase_span v))
  obtain ⟨g, rfl⟩ := onto r v ord z
  obtain ⟨i, hi'⟩ := (existsUnique_add_zsmul_mem_Ico hL s J.left).exists
  rw [zsmul_eq_mul] at hi'
  refine ⟨s + i * (F).L, (((r.world.frob v)⁻¹)^i) g, fun x hx => ?_⟩
  rw [(F).fold_row (r.phase_inj v ord) _ (r.phase_step v), ← x.fold_period _ _ s g i,
    x.fold_of_short hL _ (hx.trans hi) hi']

theorem cut_apart {J H : Band K.G} (h : r.world.Short (J ⊔ H)) (w : ℝ) :
    (F).Apart ((J \ H).profile w) (H.profile w) := by
  intro s z
  obtain ⟨t, g, e⟩ := chart r v ord h s z
  rw [e _ ((Band.support_profile_le ..).trans (sdiff_le.trans le_sup_left)),
      e _ ((Band.support_profile_le ..).trans le_sup_right)]
  classical
  by_cases hx : (t,g) ∈ H
  · left; simp [hx]
  · right; simp [hx]

theorem sheet_uniform {ι : Type} [Fintype ι] {J : ι → Band K.G}
    (hJ : ∀ i, r.world.Short (J i)) (hs : r.world.Sheet v J) (w : ℝ) :
    (Pairwise fun i j => (F).Apart ((J i).profile w) ((J j).profile w)) ∧
    (F).Uniform (∑ i, (J i).profile w) := by
  classical
  obtain ⟨U, hu, h⟩ := hs
  have h' (s g) : ∑ i, (F).fold ((J i).profile 1) s ((F).row g) = U g := by
    rw [← h s g, ← r.phase_L v]
    exact Finset.sum_congr rfl fun _ _ => (F).fold_row (r.phase_inj v ord) _ (r.phase_step v) ..
  have hw (i s z) : (F).fold ((J i).profile w) s z =
      max w 0 * (F).fold ((J i).profile 1) s z := by
    rw [(J i).profile_eq_scale w, (F).fold_scale]
  constructor
  · intro i j hij s z
    obtain ⟨g, rfl⟩ := onto r v ord z
    rw [hw, hw]
    let b k := (F).fold ((J k).profile 1) s ((F).row g)
    have bi : b i = 0 ∨ b i = 1 := by
      obtain ⟨t,k,e⟩ := chart r v ord (hJ i) s ((F).row g)
      dsimp [b]
      rw [e _ ((J i).support_profile_le 1), Band.profile_apply]
      split <;> simp
    change _ * b i = _ ∨ _ * b j = _
    rcases bi with bi|bi
    · left; rw [bi, mul_zero]
    · have le : ∑ k ∈ ({i,j} : Finset ι), b k ≤ ∑ k, b k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          (F).fold_nonneg ..
      rw [Finset.sum_pair hij, show ∑ k, b k = _ from h' s g, bi] at le
      have hj : 0 ≤ b j := (F).fold_nonneg ..
      have bj : b j = 0 := by rcases hu g with u|u <;> linarith
      right; rw [bj, mul_zero]
  · intro s t z
    obtain ⟨g, rfl⟩ := onto r v ord z
    simp_rw [(F).fold_sum (r.place v).phaseData_valid.L_pos, hw, ← Finset.mul_sum, h']

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
