module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lobby
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Blend

/-!
# Bouquet with swift local hub

Can squeeze a dummy clock against the onset, so that a strictly local
stock of actual clocks can serve any finite family of speeds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-- Close to parent. The first jump per leg is dummy; we allow its clock
to advance towards onset. All clocks still within the parent band's
δ-enlargement. -/
def Near (δ : ℝ) (t u : S.clock.Color) : Prop :=
  (∀ i j, S.clock.time u (.inl i) j > S.clock.time t (.inl i) j - δ) ∧
  (∀ i j, 0 < j.val →
    S.clock.time u (.inl i) j < S.clock.time t (.inl i) j + δ) ∧
  (∀ i j, |S.clock.time u (.inr i) j - S.clock.time t (.inr i) j| < δ)

private lemma near_self {δ : ℝ} (hp : 0 < δ) (t : S.clock.Color) : Near δ t t :=
  ⟨fun _ _ ↦ sub_lt_self _ hp, fun _ _ _ ↦ lt_add_of_pos_right _ hp,
    fun _ _ ↦ by simpa⟩

private lemma near_open (δ : ℝ) (t : S.clock.Color) : IsOpen {u | Near δ t u} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  change ∀ᶠ v in 𝓝 u, Near δ t v
  simp only [Near, eventually_and, eventually_all]
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_, fun i j ↦ ?_⟩
  · exact (continuous_apply _).continuousAt.eventually (lt_mem_nhds (hu.1 i j))
  · exact (continuous_apply (⟨.inl i, j⟩ : S.clock.Jump)).continuousAt.eventually
      (gt_mem_nhds (hu.2.1 i j hj))
  · exact ((continuous_apply _).sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (hu.2.2 i j))

private def atGap (t : S.clock.Color) (x : ℝ) : S.clock.Color
  | ⟨.inl i, j⟩ =>
    if j.val = 0 then t (S.clock.onset (.inl i)) - x else t ⟨.inl i, j⟩
  | ⟨.inr i, j⟩ => t ⟨.inr i, j⟩

variable {a : S.QuakeShape} {q : ℕ}

/-- Only dummy zero may advance. -/
structure Advanced (t u : S.clock.Color) : Prop where
  le : ∀ i j, S.clock.time t (.inl i) j ≤ S.clock.time u (.inl i) j
  leg : ∀ i j, 0 < j.val → S.clock.time u (.inl i) j = S.clock.time t (.inl i) j
  aux : ∀ i j, S.clock.time u (.inr i) j = S.clock.time t (.inr i) j

lemma Advanced.near {t u : S.clock.Color} (h : Advanced t u) {δ : ℝ} (hp : 0 < δ) :
    Near δ t u :=
  ⟨fun i j ↦ (sub_lt_self _ hp).trans_le (h.le i j),
    fun i j hj ↦ (h.leg i j hj).trans_lt (lt_add_of_pos_right _ hp),
    fun i j ↦ by simpa [h.aux]⟩

private lemma squeeze (t : S.clock.Color) (ht : t ∈ dyes a q) :
    ∃ᶠ u in 𝓝 (atGap t 0), u ∈ dyes a q ∧ Advanced t u := by
  have continuous : Continuous (atGap t) := by
    refine continuous_pi ?_
    rintro ⟨(i | i), j⟩
    · by_cases h : j.val = 0 <;> simp only [atGap, h, ite_true, ite_false] <;> fun_prop
    · simp only [atGap]; exact continuous_const
  have xlt : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i,
      t (S.clock.first (.inl i)) < t (S.clock.onset (.inl i)) - x := by
    rw [eventually_all]
    intro i
    have h : Continuous (fun x : ℝ ↦ t (S.clock.onset (.inl i)) - x) := by fun_prop
    refine h.continuousAt.eventually (lt_mem_nhds ?_)
    simp only [sub_zero]
    exact ht.1.basic.mono (.inl i) (show (0:Fin 5) < 1 by decide)
  intro no
  obtain ⟨x, pos, xt, bad⟩ := ((frequently_gt_nhds 0).and_eventually
    (xlt.and ((continuous.tendsto 0).eventually no))).exists
  apply bad
  let u := atGap t x
  have le (i j) : S.clock.time t (.inl i) j ≤ S.clock.time u (.inl i) j := by
    simp only [u, ClockData.time, atGap]
    split
    · rename_i h
      rw [show j = (0 : Fin 5) from Fin.ext h]
      exact (xt i).le
    · exact le_rfl
  have eq (i j) (hj : 0 < j.val) :
      S.clock.time u (.inl i) j = S.clock.time t (.inl i) j := by
    simp only [u, ClockData.time, atGap, ite_eq_right hj.ne']
  have mono (i) : StrictMono (S.clock.time u (.inl i)) := by
    intro j k hjk
    rw [eq i k (Nat.zero_le _ |>.trans_lt hjk)]
    simp only [u, ClockData.time, atGap]
    split
    · have hk : (1:Fin 5) ≤ k := Nat.zero_le _ |>.trans_lt hjk
      exact (sub_lt_self _ pos).trans_le ((ht.1.basic.mono _).monotone hk)
    · exact ht.1.basic.mono _ hjk
  have hi (i j) :
      S.clock.time u (.inl i) j ≤ S.clock.time t (.inl i) (4:Fin 5) := by
    rw [← eq i (4:Fin 5) (Nat.zero_lt_succ 3)]
    exact (mono i).monotone (Nat.le_of_lt_succ (show j.val < 5 from j.isLt))
  refine ⟨⟨⟨⟨?_, ?_, ht.1.basic.aux⟩, ?_⟩,
    fun i j k l ↦ (sub_le_sub (hi i j) (le k l)).trans_lt (ht.2 ..)⟩, ⟨le, eq, fun _ _ ↦ rfl⟩⟩
  · rintro (i|i)
    · exact mono _
    · exact ht.1.basic.mono _
  · exact fun i j k ↦ (sub_le_sub (hi i j) (le i k)).trans_lt (ht.1.basic.band_lt ..)
  · exact ht.1.pairwise.imp (fun h j k ↦
      (hi _ j).trans_lt ((h ..).trans_le (le _ k)))

private lemma extra (t : S.clock.Color) (ht : t ∈ dyes a q)
    (i : S.Leg) (b : Bool) :
    S.clock.extraTime (atGap t 0) (.inl i) b = t (S.clock.onset (.inl i)) := by
  change t ⟨.inl i, (1:Fin 5)⟩ + min S.clock.knob.val (min
    (t ⟨.inl i, (1:Fin 5)⟩ - (t ⟨.inl i, (1:Fin 5)⟩ - 0))
    (t ⟨.inl i, (2:Fin 5)⟩ - t ⟨.inl i, (1:Fin 5)⟩)) * _ = _
  rw [sub_zero, sub_self, min_eq_left (a := (0:ℝ)), min_eq_right S.clock.knob.property.le, zero_mul, add_zero]
  · rfl
  exact sub_nonneg.mpr (ht.1.basic.mono (.inl i) (show (1:Fin 5) < 2 by decide)).le

/-- Even with hardware knob already fixed, any hub can serve any
speeds if allowed to set the first (dummy) proper clocks close enough
to onset. All other clocks **exactly** unchanged. -/
theorem squeeze_spans (t : S.clock.Color) (ht : t ∈ dyes a q)
    {D : Type*} [Finite D] (p : D → ℕ)
    (w : D → S.clock.Panel → ℝ) (hw : ∀ d, S.clock.Native (p d) (a.order false) (w d)) :
    ∃ u ∈ dyes a q, Advanced t u ∧
      ∀ᶠ v in 𝓝 u, ∀ d, S.clock.Spans (p d) (a.order false) v (w d) := by
  have ev : ∀ᶠ v in 𝓝 (atGap t 0), ∀ d, S.clock.Spans (p d) (a.order false) v (w d) := by
    rw [eventually_all]
    refine fun d ↦ (hw d).eventually_spans_of_eq (fun i ↦ ?_)
    simp [ClockData.reach, extra _ ht]
  obtain ⟨u, ⟨good, adv⟩, e⟩ := ((squeeze _ ht).and_eventually ev.eventually_nhds).exists
  exact ⟨u, good, adv, e⟩

theorem bouquet_swift {ι : Type} [Fintype ι]
    (hq : 1 < q) (cols : ι → S.clock.Color) (hc : ∀ i, cols i ∈ dyes a q)
    (o : ι) {δ : ℝ} (hδ : 0 < δ) {D : Type*} [Finite D] (p : D → ℕ)
    (w : D → S.clock.Panel → ℝ) (hw : ∀ d, S.clock.Native (p d) (a.order false) (w d)) :
    ∃ s, Polished s a q ∧ Records s cols ∧
      (∀ d, Swift s a (p d) (w d)) ∧
      (∀ c, ∃ i, Near δ (cols i) (s.X c)) ∧
      ∃ B : Blend s cols (fun i ↦ dyes a q ∩ {u | Near δ (cols i) u}) δ,
        B.hub.1 = o := by
  let U i := dyes a q ∩ {u | Near δ (cols i) u}
  have op i : IsOpen (U i) := isOpen_dyes.inter (near_open ..)
  obtain ⟨t, ht, adv, he⟩ := squeeze_spans _ (hc o) p w hw
  have hu : t ∈ U o := ⟨ht, adv.near hδ⟩
  obtain ⟨z, rat, sp, hz⟩ :=
    ((S.clock.frequently_ratLen t).and_eventually
      (he.and (show ∀ᶠ u in 𝓝 t, u ∈ U o from (op o).mem_nhds hu))).exists
  obtain ⟨s, pol, recd, all_local, rfl, blend⟩ := bouquet_at hq cols U op
    (fun _ ↦ Set.inter_subset_left) (fun i ↦ ⟨hc i, near_self hδ _⟩) z o hz hδ
  refine ⟨s, pol, recd, fun d ↦ ⟨sp d, rat⟩, fun c ↦ ?_, blend⟩
  obtain ⟨i, h⟩ := all_local c
  exact ⟨i, h.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
