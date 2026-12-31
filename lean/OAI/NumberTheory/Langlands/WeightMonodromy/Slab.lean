module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RayBasic
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Grid
import OAI.NumberTheory.Langlands.BandMeasure
import Mathlib.Tactic.Linarith

/-!
# Injectivity of masks in a period

If `w * log(p)` fits the width, then at an ordinary place over p,
any disjoint family of short masks in some common log(p)-interval
has full target rank in the slab. We fill up the interval with
extra masks and use the sheet law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {V A G ι : Type} {C : Ac} [Abel C] [Measured C]

/-- Mask interpolation criterion at a place.
Use `Diagram.Valid.slab_inject`. -/
def SlabInject (D : Diagram C V A G) (W : World V A G) (x : A → ℝ)
    (w : ℝ) (s : Finset ι) (J : ι → Band G) (v : V) : Prop :=
  ∀ l u : ℝ, l ≤ u →
    rk (s.sup fun i => (((D.loc v).emit (W.hub v x) w (J i) x).seg l u).range) =
      W.n v * (u - l) * ∑ i ∈ s, mass w (J i)

variable {W : World V A G} {v : V} {L a : ℝ}

theorem sheet_of_period [Fintype ι] {J : ι → Band G} (hl : 0 < W.L v)
    (h : univ.sup J = Band.Ico a (a + W.L v))
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) :
    W.Sheet v J := by
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, fun s g => ?_⟩
  obtain ⟨m, hm, hu⟩ := existsUnique_add_zsmul_mem_Ico hl s a
  simp only [zsmul_eq_mul] at hm hu
  have hf (i) : ((J i).profile 1).fold (W.L v) (W.frob v)⁻¹ s g =
      (J i).profile 1 (s + m * W.L v) (((W.frob v)⁻¹ ^ m) g) := by
    apply tsum_eq_single m
    intro n hne
    rw [Band.profile_apply, ite_eq_right]
    have hsub : J i ≤ Band.Ico a (a + W.L v) := h ▸ le_sup (mem_univ i)
    exact fun hn => hne (hu _ (hsub hn))
  have hm' : (s + m * W.L v, ((W.frob v)⁻¹ ^ m) g) ∈ univ.sup J := by rw [h]; exact hm
  obtain ⟨i, hi, him⟩ := Band.mem_finset_sup.mp hm'
  simp_rw [hf, Band.profile_apply]
  rw [sum_eq_single_of_mem i hi, ite_eq_left him, max_eq_left zero_le_one]
  exact fun j _ hne => ite_eq_right (Band.disjoint_iff.mp (hd hne.symm) him)

private lemma exists_partition [Nonempty G] (L : ℝ) {δ : ℝ} (hp : 0 < δ) (a : ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (K : κ → Band G),
      (∀ j, (K j).span ≤ δ) ∧
      univ.sup K = Band.Ico a (a + L) ∧ (Pairwise fun i j => Disjoint (K i) (K j)) := by
  let S : Seg := ⟨a, a + L⟩
  obtain ⟨R, hr, he, hlo, hhi⟩ :
      ∃ R : ℝ, 1 ≤ R ∧ exp (-4 * R) ≤ δ ∧ -(2 * R) ≤ S.lo ∧ S.hi ≤ 2 * R := by
    obtain ⟨R, h⟩ := exists_gt (max (max 1 (-log δ)) (max (-S.lo) S.hi))
    simp only [max_lt_iff] at h
    refine ⟨R, h.1.1.le, (le_log_iff_exp_le hp).mp ?_, ?_, ?_⟩ <;> linarith only [h]
  let K (i : S.Index (grid R)) : Band G := Band.Ico i.seg.lo i.seg.hi
  have hp := Seg.Index.partition S (grid R)
  refine ⟨_, inferInstance, K, fun i => ?_, ?_, ?_⟩
  · rw [Band.span, Band.left_Ico (hp.pos i), Band.right_Ico (hp.pos i)]
    exact (i.fine hr (Subset.refl _) hlo hhi).trans he
  · ext s g
    rw [Band.mem_finset_sup]
    constructor
    · rintro ⟨i, -, hi⟩
      exact Seg.mem_mono (hp.le i) hi
    · intro hs
      obtain ⟨i, hi⟩ := hp.cover hs
      exact ⟨i, mem_univ _, hi⟩
  · exact fun i j hne => Band.disjoint_iff.mpr
      (fun s _ hi hj => hne (hp.unique ⟨s, hi, hj⟩))

variable [Nonempty G] {s : Finset ι} {J : ι → Band G}

private lemma complete (hp : 0 < W.span) (hJ : ∀ i ∈ s, W.Short (J i))
    (h : ∀ i ∈ s, J i ≤ Band.Ico a (a + L))
    (hd : (s : Set ι).PairwiseDisjoint J) :
    ∃ (κ : Type) (_ : Fintype κ) (M : (s ⊕ κ) → Band G),
      (∀ i, M (.inl i) = J i.val) ∧ (∀ i, W.Short (M i)) ∧
      univ.sup M = Band.Ico a (a + L) ∧ (Pairwise fun i j => Disjoint (M i) (M j)) := by
  obtain ⟨κ, iκ, K, hK, he, hd'⟩ := exists_partition (G := G) L hp a
  let M : (s ⊕ κ) → Band G := Sum.elim (fun i => J i) (fun j => K j \ s.sup J)
  have hmk (j) : M (.inr j) ≤ K j := sdiff_le
  refine ⟨κ, iκ, M, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hJ _ i.property
    · exact shorter (hK _) (hmk j)
  · refine le_antisymm (Finset.sup_le ?_) ?_
    · rintro (i | j) _
      · exact h _ i.property
      · exact (hmk j).trans ((le_sup (mem_univ j)).trans_eq he)
    intro p h0
    rw [Band.mem_finset_sup]
    by_cases hx : p ∈ s.sup J
    · obtain ⟨i, hi, hm⟩ := Band.mem_finset_sup.mp hx
      exact ⟨.inl ⟨i, hi⟩, mem_univ _, hm⟩
    · rw [← he] at h0
      obtain ⟨j, -, hm⟩ := Band.mem_finset_sup.mp h0
      exact ⟨.inr j, mem_univ _, hm, hx⟩
  · have cross (i j) : Disjoint (M (.inl i)) (M (.inr j)) :=
      Band.disjoint_iff.mpr fun _ _ hi hj =>
        hj.2 (Band.mem_finset_sup.mpr ⟨_, i.property, hi⟩)
    rintro (i | i) (j | j) hne
    · exact hd i.property j.property (fun h => hne (congrArg _ (Subtype.ext h)))
    · exact cross i j
    · exact (cross j i).symm
    · exact (hd' (fun h => hne (congrArg _ h))).mono (hmk i) (hmk j)

variable [Fintype V] [Fintype A] [Finite G]
  {D : Diagram C V A G} {x : A → ℝ} {w : ℝ}

theorem _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.slab_inject
    (d : D.Valid W) (hx : 0 ≤ width x) (hw : 0 ≤ w)
    (hv : v ∈ W.ordinary) (hl : 0 < W.L v) (hfit : w * W.L v ≤ width x)
    (hp : 0 < W.span) (hJ : ∀ i ∈ s, W.Short (J i))
    (h : ∀ i ∈ s, J i ≤ Band.Ico a (a + W.L v))
    (hd : (s : Set ι).PairwiseDisjoint J) : SlabInject D W x w s J v := by
  obtain ⟨κ, _, M, hm, hshort, he, hdM⟩ := complete hp hJ h hd
  have hmass : ∑ i, mass w (M i) ≤ width x := by
    have hn : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    unfold mass
    rw [← mul_sum, ← sum_div, ← Band.mass_finset_sup, he, Band.mass_Ico,
      add_sub_cancel_left, max_eq_left hl.le, mul_div_cancel_left₀ _ hn]
    · exact hfit
    · exact fun _ _ _ _ hn => hdM hn
  intro l u hlu
  let y (K : Band G) := (((D.loc v).emit (W.hub v x) w K x).seg l u).range
  have heq : rk (univ.sup fun i => y (M i)) =
      W.n v * (u - l) * ∑ i, mass w (M i) := by
    rw [← min_eq_right hmass]
    exact (d.ordinary hv).sheet hx rfl hw M hshort (sheet_of_period hl he hdM) hlu
  have hr := isRank_rk (Sb.rk_bot (((D.loc v).slab x) l u))
  have hub {α : Type} (t : Finset α) (I : α → Band G) (hI : ∀ j ∈ t, W.Short (I j)) :
      rk (t.sup fun j => y (I j)) ≤ W.n v * (u - l) * ∑ j ∈ t, mass w (I j) := by
    rw [mul_sum]
    refine (hr.finset_sup_le ..).trans (sum_le_sum fun j hj => ?_)
    dsimp only [y]
    apply ((len C).rk_le_src _).trans
    rw [((d.basic v).jet _ hw (hI j hj)).len hlu]
    exact le_of_eq (by ring)
  refine le_antisymm (hub s J hJ) ?_
  rw [Fintype.sum_sum_type, mul_add] at heq
  simp_rw [hm] at heq
  rw [sum_coe_sort s (fun i => mass w (J i))] at heq
  have hr' := hr.sup_le (s.sup fun i => y (J i)) (univ.sup fun j => y (M (.inr j)))
  apply le_of_add_le_add_right
  apply le_trans _ (add_le_add le_rfl (hub univ (fun j => M (.inr j)) (fun j _ => hshort (.inr j))))
  rw [← heq]
  apply le_trans _ hr'
  refine hr.mono (Finset.sup_le ?_)
  rintro (i | j) _
  · rw [hm]
    exact (le_sup (f := fun i => y (J i)) i.property).trans le_sup_left
  · exact (le_sup (f := fun j => y (M (.inr j))) (mem_univ j)).trans le_sup_right

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
