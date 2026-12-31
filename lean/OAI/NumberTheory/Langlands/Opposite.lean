module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.Data.Rat.Encodable

/-!
# Opposite flag

Given a scored flag whose cuts (even just closed cuts at rational thresholds)
admit complements, we may choose an opposite flag, i.e. complements throughout
the chain in reverse order. Used in our version of P1 calculus:portable.
-/

@[expose] public section

open Set Filter Topology
open scoped OAI.NumberTheory.Langlands.RankMetric

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L]

section

variable [IsModularLattice L]

private theorem adjust {x y a b : L} (hx : IsCompl x y) (ha : IsCompl a b) (h : x ≤ a) :
    IsCompl x (b ⊔ y ⊓ a) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [← inf_eq_left.mpr h, inf_assoc, ← inf_sup_assoc_of_le b inf_le_right,
      ha.inf_eq_bot, bot_sup_eq, ← inf_assoc, hx.inf_eq_bot, bot_inf_eq]
  · rw [sup_left_comm, ← sup_inf_assoc_of_le y h, hx.sup_eq_top, top_inf_eq, ha.symm.sup_eq_top]

/-- Make complements compatible throughout a countable chain.
At each step, adjust all complements to make them compatible at a chosen
anchor. Already compatible pairs remain so; positions already compatible with
all others remain fixed. -/
theorem compatible_complements {ι : Type*} [LinearOrder ι] [Countable ι]
    {x : ι → L} (hx : Monotone x) (h : ∀ i, ∃ y, IsCompl (x i) y) :
    ∃ y : ι → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) := by
  choose y hy using h
  cases isEmpty_or_nonempty ι
  · exact ⟨y, fun i ↦ isEmptyElim i, hy⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let step (a : ι) (z : ι → L) (i : ι) :=
    if i ≤ a then z a ⊔ z i ⊓ x a else z a ⊓ (z i ⊔ x a)
  let y' : ℕ → ι → L := Nat.rec y (fun n ↦ step (e n))
  have comp (n) : ∀ i, IsCompl (x i) (y' n i) := by
    induction n with
    | zero => exact hy
    | succ n ih =>
      intro i
      change IsCompl _ (step _ (y' n) i)
      unfold step
      split
      · exact adjust (ih i) (ih _) (hx ‹_›)
      · exact (adjust (ih i).dual (ih (e n)).dual (hx (not_le.mp ‹_›).le)).ofDual
  let t := Function.surjInv he
  have ord (n : ℕ) {i j} (hij : i ≤ j) (h : min (t i) (t j) < n) :
      y' n j ≤ y' n i := by
    induction n with
    | zero => simp at h
    | succ n ih =>
      change step (e n) (y' n) j ≤ step (e n) (y' n) i
      rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h | h
      · subst n
        rcases hij.eq_or_lt with rfl | lt
        · exact le_rfl
        rcases le_total (t i) (t j) with h | h
        · rw [min_eq_left h, Function.surjInv_eq he]
          simp [step, lt.not_ge]
        · rw [min_eq_right h, Function.surjInv_eq he]
          simp [step, hij]
      unfold step
      by_cases hj : j ≤ e n
      · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
        exact sup_le_sup_left (inf_le_inf_right _ (ih h)) _
      rw [ite_eq_right hj]
      split
      · exact inf_le_left.trans le_sup_left
      · exact inf_le_inf_left _ (sup_le_sup_right (ih h) _)
  have stable {i n} (h : t i < n) : y' (t i + 1) i = y' n i := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [ih]
      change y' n i = step (e n) (y' n) i
      unfold step
      split <;> rename_i hi
      · rw [inf_comm, ← sup_inf_assoc_of_le _
          (ord _ hi (lt_of_le_of_lt (min_le_left ..) h)),
          (comp n _).symm.sup_eq_top, top_inf_eq]
      · rw [sup_comm, ← inf_sup_assoc_of_le _ (ord _ (not_le.mp hi).le (lt_of_le_of_lt (min_le_right ..) h)),
          (comp n _).symm.inf_eq_bot, bot_sup_eq]
  refine ⟨fun i ↦ y' (t i + 1) i, ?_, fun i ↦ comp (t i + 1) i⟩
  intro i j hij
  obtain ⟨n, hn⟩ := exists_gt (max (t i) (t j))
  obtain ⟨hi,hj⟩ := max_lt_iff.mp hn
  dsimp only
  rw [stable hi, stable hj]
  exact ord _ hij (lt_of_le_of_lt (min_le_left ..) hi)

end

variable [Ranked L] [CutOK L]

private theorem extremes_compl {ι : Type*} [LinearOrder ι] [Nonempty ι]
    {x y : ι → L} (hx : Monotone x) (hy : Antitone y)
    (h : ∀ i, IsCompl (x i) (y i)) : IsCompl (⨅ i, x i) (⨆ i, y i) := by
  let := Ranked.metricSpace L
  have a := tendsto_atBot_iInf hx
  have b := tendsto_atBot_iSup hy
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (a.inf_nhds b) tendsto_const_nhds
      (Eventually.of_forall fun i ↦ (h i).inf_eq_bot),
    tendsto_nhds_unique_of_eventuallyEq (a.sup_nhds b) tendsto_const_nhds
      (Eventually.of_forall fun i ↦ (h i).sup_eq_top)⟩

theorem Score.exists_mirror (F : Score L) (h : ∀ q : ℚ, ∃ y, IsCompl (F.ge (-q)) y) :
    ∃ G : Score L, ∀ t, IsCompl (F.ge (-t)) (G.gt t) := by
  have hm : Monotone (fun t ↦ F.ge (-t)) := fun _ _ hij ↦ F.ge_antitone (neg_le_neg hij)
  obtain ⟨y, hy, c⟩ := compatible_complements
    (show Monotone fun q : ℚ ↦ F.ge (-q) from fun _ _ h ↦ hm (by exact_mod_cast h)) h
  let Y (t : ℝ) := ⨆ q : {q : ℚ // t < q}, y q
  have comp (t : ℝ) : IsCompl (F.ge (-t)) (Y t) := by
    have : Nonempty {q : ℚ // t < q} := by obtain ⟨q,h⟩ := exists_rat_gt t; exact ⟨⟨q,h⟩⟩
    rw [show F.ge (-t) = ⨅ q : {q : ℚ // t < q}, F.ge (-q.val) by
      refine le_antisymm (le_iInf fun q ↦ hm q.property.le) ?_
      rw [F.ge_eq (-t)]
      refine le_iInf₂ fun s hs ↦ ?_
      obtain ⟨q,a,b⟩ := exists_rat_btwn (show t < -s by simpa using neg_lt_neg hs)
      exact iInf_le_of_le ⟨q,a⟩ (F.ge_antitone (show s < -(q : ℝ) by simpa using neg_lt_neg b).le)]
    exact extremes_compl (fun _ _ h ↦ hm (Rat.cast_le.mpr h)) (fun _ _ h ↦ hy h)
      (fun q ↦ c q)
  have ha : Antitone Y := fun _ _ h ↦
    iSup_le fun q ↦ le_iSup_of_le ⟨q.val,h.trans_lt q.property⟩ le_rfl
  have top : (⨆ t, Y t) = ⊤ := by
    simpa [neg_surjective.iInf_comp F.ge] using (extremes_compl hm ha comp).sup_eq_top
  have bot : (⨅ t, Y t) = ⊥ := by
    have b : IsCompl (⨅ t, Y t) (⨆ t, F.ge (-t)) :=
      extremes_compl (ι := ℝᵒᵈ) (fun _ _ h ↦ ha h) (fun _ _ h ↦ hm h) fun t ↦ (comp t).symm
    simpa [neg_surjective.iSup_comp F.ge] using b.inf_eq_bot
  refine ⟨ofAntitone Y ha top bot, fun t ↦ ?_⟩
  rw [gt_ofAntitone, show (⨆ s > t, Y s) = Y t by
    refine le_antisymm (iSup₂_le fun _ h ↦ ha h.le) (iSup_le fun q ↦ ?_)
    obtain ⟨s,a,b⟩ := exists_between q.property
    exact le_iSup₂_of_le s a (le_iSup_of_le ⟨q.val,b⟩ le_rfl)]
  exact comp t

end OAI.NumberTheory.Langlands
