module

public import OAI.NumberTheory.Langlands.Plaques.WeightFD
public import OAI.NumberTheory.Langlands.Plaques.WeightAction
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Extending additive functions on independent plaques, first step

Bounded variation by union of selected cells. Build a functional by
succession of cuts, then ultralimit. Invariance via averaging later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Set Filter _root_.Topology

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable (P : Plaques J D)

def CoinAdd (U : Subgroup J) (O : Set J) (t : Set D → ℂ) : Prop :=
  ∀ ⦃a b⦄, P.Coin U O a → P.Coin U O b → P.Coin U O (a ∪ b) →
    Disjoint a b → t (a ∪ b) = t a + t b

variable {P} {U : Subgroup J} {O : Set J} {t : Set D → ℂ} {a b : Set D}

lemma CoinAdd.empty (h : P.CoinAdd U O t) : t ∅ = 0 := by
  have he := coin_empty P U O
  simpa using h he he (by simpa) (disjoint_empty _)

lemma CoinAdd.cut (h : P.CoinAdd U O t) (ha : P.Coin U O a)
    (hb : b ∈ P.large) (fb : Fixed U b) :
    t a = t (a ∩ b) + t (a \ b) := by
  have key := h (ha.inter hb fb) (ha.sdiff hb fb) (by simpa)
    (disjoint_left.mpr fun _ he he' => he'.2 he.2)
  simpa using key


private def price (z : Fin 4 → ℂ) : ℝ :=
  (z 0).re - (z 1).re + (z 2).im - (z 3).im

private def Reads (P : Plaques J D) (U : Subgroup J) (O : Set J) (t : Set D → ℂ)
    (s : Finset {x // P.Coin U O x}) (b : Set D) (f : BFun D →L[ℂ] ℂ) : Prop :=
  ∀ a (ha : P.Coin U O a), (⟨a,ha⟩ ∈ s ∨ b ⊆ a ∨ Disjoint b a) →
    f (ind a) = t (a ∩ b)

private lemma read_one (h : P.CoinAdd U O t) (s : Finset {x // P.Coin U O x})
    (b : Set D) (hb : b ∈ P.large) (fb : Fixed U b) (ib : Independent (O \ U) b) :
    ∃ f, Reads P U O t s b f ∧
      ∃ c : Fin 4 → Set D, (∀ i, P.Coin U O (c i) ∧ c i ⊆ b) ∧ ‖f‖ ≤ price (t ∘ c) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    by_cases ok : b ∈ P.small ∧ b.Nonempty
    · obtain ⟨hs,x,hx⟩ := ok
      have bc : P.Coin U O b := ⟨hs,fb,ib⟩
      refine ⟨t b • evalCLM x, ?_, ?_⟩
      · rintro a ha (h'|h'|h')
        · simp at h'
        · simp [ind_apply, h' hx, inter_eq_self_of_subset_right h']
        · simp [ind_apply, disjoint_left.mp h' hx, h'.symm.inter_eq, h.empty]
      · let cp (r : ℝ) := if 0 ≤ r then b else ∅
        let cm (r : ℝ) := if 0 ≤ r then ∅ else b
        refine ⟨fun i => if i=0 then cp (t b).re else if i=1 then cm (t b).re
          else if i=2 then cp (t b).im else cm (t b).im, ?_, ?_⟩
        · intro i
          dsimp only [cp,cm]
          split_ifs <;> first | exact ⟨bc,Subset.rfl⟩ | exact ⟨coin_empty .., empty_subset _⟩
        · rw [norm_smul]
          have hn : ‖evalCLM x‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun y => by
              simpa using norm_apply_le y x)
          apply le_trans (mul_le_of_le_one_right (norm_nonneg _) hn)
          have re : |(t b).re| = (t (cp (t b).re)).re - (t (cm (t b).re)).re := by
            unfold cp cm
            split
            · simp [abs_of_nonneg ‹_›,h.empty]
            · rename_i h'
              simp [abs_of_neg (not_le.mp h'),h.empty]
          have im : |(t b).im| = (t (cp (t b).im)).im - (t (cm (t b).im)).im := by
            unfold cp cm
            split
            · simp [abs_of_nonneg ‹_›,h.empty]
            · rename_i h'
              simp [abs_of_neg (not_le.mp h'),h.empty]
          apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
          rw [re,im, ← add_sub_assoc]; exact le_rfl
    · refine ⟨0, ?_, fun _ => ∅, fun _ => ⟨coin_empty .., empty_subset _⟩,
        by simp [price,h.empty]⟩
      rintro a ha (h'|h'|h')
      · simp at h'
      · have : b = ∅ := not_nonempty_iff_eq_empty.mp fun hne =>
          ok ⟨P.mono hb ha.small h',hne⟩
        simp [this,h.empty]
      · simp [h'.symm.inter_eq,h.empty]
  | @insert a s _ ih =>
    obtain ⟨a,ha⟩ := a
    have hla := P.sub ha.small
    obtain ⟨f,hf,c,hc,hfc⟩ := ih (b ∩ a) (P.alg.inter_mem hb hla)
      (fun j hj => by rw [preimage_inter,fb j hj,ha.fixed j hj])
      (fun j hj => (ib j hj).mono inter_subset_left (preimage_mono inter_subset_left))
    obtain ⟨g,hg,d,hd,hgd⟩ := ih (b \ a) (P.alg.sdiff_mem hb hla)
      (fun j hj => by rw [preimage_sdiff,fb j hj,ha.fixed j hj])
      (fun j hj => (ib j hj).mono sdiff_subset (preimage_mono sdiff_subset))
    have sub (i) : c i ∪ d i ⊆ b :=
      union_subset ((hc i).2.trans inter_subset_left) ((hd i).2.trans sdiff_subset)
    have hu (i) : P.Coin U O (c i ∪ d i) :=
      ⟨P.ring.union_mem (hc i).1.small (hd i).1.small, fun j hj => by
        rw [preimage_union,(hc i).1.fixed j hj,(hd i).1.fixed j hj],
       fun j hj => (ib j hj).mono (sub i) (preimage_mono (sub i))⟩
    refine ⟨f+g,?_,fun i => c i ∪ d i,fun i => ⟨hu i,sub i⟩,?_⟩
    · intro x hx D
      simp only [Finset.mem_insert, Subtype.mk.injEq] at D
      rw [add_apply, hf x hx, hg x hx, ← inter_assoc, ← inter_sdiff_assoc]
      · exact (h.cut (hx.inter hb fb) hla ha.fixed).symm
      · rcases D with (rfl|H)|H|H
        · exact .inr (.inr disjoint_sdiff_left)
        · exact .inl H
        · exact .inr (.inl (sdiff_subset.trans H))
        · exact .inr (.inr (H.mono_left sdiff_subset))
      · rcases D with (rfl|H)|H|H
        · exact .inr (.inl inter_subset_right)
        · exact .inl H
        · exact .inr (.inl (inter_subset_left.trans H))
        · exact .inr (.inr (H.mono_left inter_subset_left))
    · have he (i) : t (c i ∪ d i) = t (c i) + t (d i) :=
        h (hc i).1 (hd i).1 (hu i) (disjoint_left.mpr fun _ u v =>
          ((hd i).2 v).2 ((hc i).2 u).2)
      apply le_trans ((norm_add_le ..).trans (add_le_add hfc hgd))
      simp only [price, Function.comp_apply, he, Complex.add_re, Complex.add_im]
      exact le_of_eq (by ring)

private lemma all_read (h : P.CoinAdd U O t) (C : ℝ)
    (hC : ∀ b, P.Coin U O b → ‖t b‖ ≤ C)
    (hb : b ∈ P.large) (fb : Fixed U b) (ib : Independent (O \ U) b) :
    ∃ f : BFun D →L[ℂ] ℂ, ‖f‖ ≤ 4*C ∧ ∀ a, P.Coin U O a → f (ind a) = t (a ∩ b) := by
  classical
  let X := Finset {x // P.Coin U O x}
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (coin_empty ..))
  have read (s : X) : ∃ f, Reads P U O t s b f ∧ ‖f‖ ≤ 4*C := by
    obtain ⟨f,hf,c,hc,hfc⟩ := read_one h s b hb fb ib
    refine ⟨f,hf,hfc.trans ?_⟩
    have hr (i) := abs_le.mp ((Complex.abs_re_le_norm _).trans (hC _ (hc i).1))
    have hi (i) := abs_le.mp ((Complex.abs_im_le_norm _).trans (hC _ (hc i).1))
    simp only [price, Function.comp_apply]
    linarith [hr 0, hr 1, hi 2, hi 3]
  choose f hf nf using read
  let l := Ultrafilter.of (atTop (α := X))
  have (x : BFun D) : ∃ y, ‖y‖ ≤ 4*C*‖x‖ ∧ Tendsto (fun s => f s x) l (𝓝 y) := by
    obtain ⟨y,hy,h⟩ := (isCompact_closedBall (0:ℂ) (4*C*‖x‖)).ultrafilter_le_nhds'
      (l.map (fun s => f s x)) (show ∀ᶠ s in (l : Filter X), f s x ∈ _ from
        Eventually.of_forall fun s => by simpa using (f s).le_of_opNorm_le (nf s) x)
    exact ⟨y, by simpa using hy, h⟩
  choose g ng hg using this
  let q : BFun D →ₗ[ℂ] ℂ := {
    toFun := g
    map_add' x y := tendsto_nhds_unique (hg _) (by simpa using (hg x).add (hg y))
    map_smul' r x := tendsto_nhds_unique (hg _) (by simpa using (hg x).const_smul r) }
  refine ⟨q.mkContinuous _ ng, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ng,
    fun a ha => tendsto_nhds_unique (hg _) ?_⟩
  apply tendsto_const_nhds.congr'
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({⟨a,ha⟩} : X)] with s hs
  exact (hf s a ha (.inl (Finset.singleton_subset_iff.mp hs))).symm

lemma exists_bounded_test (col : P.Colorable U (O \ U)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, P.CoinAdd U O t → ∀ C : ℝ,
      (∀ b, P.Coin U O b → ‖t b‖ ≤ C) →
      ∃ f : BFun D →L[ℂ] ℂ, ‖f‖ ≤ K*C ∧ ∀ a, P.Coin U O a → f (ind a) = t a := by
  obtain ⟨n,s,hs,hd,cover⟩ := col
  refine ⟨4*n, by positivity, ?_⟩
  intro t h C hC
  choose f nf hf using fun i => all_read h C hC (hs i).1 (hs i).2.1 (hs i).2.2
  refine ⟨∑ i, f i, ?_, ?_⟩
  · apply (norm_sum_le_of_le _ (fun i _ => nf i)).trans
    simp; exact le_of_eq (by ring)
  intro a ha
  simp only [sum_apply, hf _ a ha]
  suffices ∀ l : Finset (Fin n), ∀ a, P.Coin U O a → a ⊆ ⋃ i ∈ l, s i →
      ∑ i ∈ l, t (a ∩ s i) = t a from this _ a ha (by simp [cover])
  intro l
  induction l using Finset.induction_on with
  | empty => rintro a ha he; simp at he; simp [he,h.empty]
  | @insert i l hi ih =>
    intro a ha he
    rw [Finset.sum_insert hi]
    apply Eq.trans _ (h.cut ha (hs i).1 (hs i).2.1).symm
    congr 1
    apply Eq.trans _ (ih (a \ s i) (ha.sdiff (hs i).1 (hs i).2.1) ?_)
    · apply Finset.sum_congr rfl
      intro j hj
      have dj := hd (show i ≠ j by rintro rfl; contradiction)
      congr 1
      exact Subset.antisymm
        (fun _ ⟨ha,hj⟩ => ⟨⟨ha, disjoint_right.mp dj hj⟩,hj⟩)
        (inter_subset_inter_left _ sdiff_subset)
    · intro x hx
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (he hx.1)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hx.2 h).elim
      · exact mem_iUnion₂.mpr ⟨j,hj,h⟩

end OAI.NumberTheory.Langlands.Plaques
