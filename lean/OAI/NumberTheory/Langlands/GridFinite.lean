module

public import OAI.NumberTheory.Langlands.RankedGrid
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith

/-!
# Joining grids on finite posets

The finite construction for P1 calculus:grid. We add a row at a time,
in decreasing order in the first poset. This ordering gives the rank
exactly at each step and makes modularity transparent. A finite grid's
law is automatic once the upper event assignments preserve lattice
operations, by extracting atomic masses from ranks.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {Ω : Type*} [PartialOrder Ω] [MeasurableSpace Ω]
  [Finite Ω] [MeasurableSingletonClass Ω]

lemma ici (i : Ω) : UpperEvent (Ici i) :=
  ⟨(to_countable _).measurableSet, isUpperSet_Ici i⟩

lemma ioi (i : Ω) : UpperEvent (Ioi i) :=
  ⟨(to_countable _).measurableSet, isUpperSet_Ioi i⟩

/-- Add one point with all larger points already included. -/
public theorem UpperEvent.induction_finite
    {P : Set Ω → Prop}
    (base : P ∅)
    (step : ∀ (s : Set Ω), UpperEvent s → ∀ i, i ∉ s →
      s ∩ Ici i = Ioi i → s ∪ Ici i = s ∪ {i} →
      P s → P (s ∪ Ici i)) :
    ∀ s : Set Ω, UpperEvent s → P s := by
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact base
    obtain ⟨i, hi, hm⟩ := (s.toFinite).exists_minimal hne
    let t := s \ {i}
    have hn : i ∉ t := fun h => h.2 rfl
    have lt : t < s := ⟨sdiff_subset, fun h => hn (h hi)⟩
    have ht : UpperEvent t := by
      refine ⟨hs.meas.diff (measurableSet_singleton i), ?_⟩
      intro x y hxy hx
      refine ⟨hs.upper hxy hx.1, ?_⟩
      rintro (rfl : y = i)
      exact hx.2 (le_antisymm hxy (hm hx.1 hxy))
    have inter : t ∩ Ici i = Ioi i :=
      Set.ext fun _ => ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm h.1.2),
        fun (h : i < _) => ⟨⟨hs.upper h.le hi, h.ne'⟩, h.le⟩⟩
    have single : t ∪ {i} = s := sdiff_union_of_subset (singleton_subset_iff.mpr hi)
    have both : t ∪ Ici i = s := by
      refine Subset.antisymm (union_subset lt.le (fun _ h => hs.upper h hi)) ?_
      rw [← single]
      exact union_subset_union (Subset.refl _) (singleton_subset_iff.mpr self_mem_Ici)
    rw [← both]
    exact step t ht i hn inter (both.trans single.symm) (ih t lt ht)


namespace Grid

/-- On a finite poset a monotone modular set function on the upper sets is a measure. -/
public theorem exists_measure_finite (v : Set Ω → ℝ) (hv : v ∅ = 0)
    (mon : ∀ s t, UpperEvent s → UpperEvent t → s ⊆ t → v s ≤ v t)
    (add : ∀ s t, UpperEvent s → UpperEvent t → v (s ∪ t) + v (s ∩ t) = v s + v t) :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ s, UpperEvent s → μ.real s = v s := by
  let w (i : Ω) : NNReal := ⟨v (Ici i) - v (Ioi i),
    sub_nonneg.mpr (mon _ _ (ioi i) (ici i) Ioi_subset_Ici_self)⟩
  let μ := Measure.sum fun i => w i • Measure.dirac i
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have point (i) : μ.real {i} = v (Ici i) - v (Ioi i) := by
    change μ.real {i} = (w i : ℝ)
    rw [measureReal_def, Measure.sum_apply_of_countable, tsum_eq_single i]
    · simp
    · intro j hj
      simp [hj]
  refine ⟨μ, inferInstance, UpperEvent.induction_finite (by simp [hv]) ?_⟩
  intro s hs i hi inter eq ih
  have h := add _ _ hs (ici i)
  rw [inter, eq] at h
  rw [eq, measureReal_union (disjoint_singleton_right.mpr hi) (measurableSet_singleton i),
    ih, point]
  linarith


variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- On a finite poset the law comes for free.
We take the meet condition via its equivalent rank form. -/
public theorem exists_of_finite_cuts (g : Set Ω → L)
    (ge : g ∅ = ⊥) (gu : g univ = ⊤)
    (join : ∀ s t, UpperEvent s → UpperEvent t → g (s ∪ t) = g s ⊔ g t)
    (modular : ∀ s t, UpperEvent s → UpperEvent t →
      rk (g (s ∪ t)) + rk (g (s ∩ t)) = rk (g s) + rk (g t)) :
    ∃ G : Grid Ω L, ∀ s, UpperEvent s → G.cut s = g s := by
  have mono {s t} (hs : UpperEvent s) (ht : UpperEvent t) (h : s ⊆ t) : g s ≤ g t := by
    rw [← sup_eq_right, ← join s t hs ht, union_eq_self_of_subset_left h]
  obtain ⟨μ, _, hμ⟩ := exists_measure_finite (fun s => rk (g s)) (by rw [ge, rk_bot])
    (fun _ _ hs ht h => rk_mono (mono hs ht h)) modular
  refine ⟨Grid.of μ g (join _ _) ?_ gu (fun hs => (hμ _ hs).symm),
    fun s hs => cut_of _ _ _ _ _ _ hs⟩
  intro s t hs ht
  refine eq_of_le_of_rk_ge
    (le_inf (mono (hs.inter ht) hs inter_subset_left) (mono (hs.inter ht) ht inter_subset_right)) ?_
  have := modular _ _ hs ht
  rw [join s t hs ht, ← rk_sup_add_rk_inf (g s), add_right_inj] at this
  exact this.ge


variable {Θ : Type*} [PartialOrder Θ] [MeasurableSpace Θ]

def row (X : Set (Ω × Θ)) (i : Ω) : Set Θ := Prod.mk i ⁻¹' X

omit [Finite Ω] [MeasurableSingletonClass Ω] in
lemma upper_row {X : Set (Ω × Θ)} (hX : UpperEvent X) (i : Ω) :
    UpperEvent (row X i) :=
  hX.preimage (measurable_const.prodMk measurable_id) (fun _ _ h => ⟨le_rfl, h⟩)

def acc (G : Grid Ω L) (H : Grid Θ L) (s : Set Ω) (X : Set (Ω × Θ)) : L :=
  ⨆ i ∈ s, H.cut (row X i) ⊓ G.cut (Ici i)

variable {G : Grid Ω L} {H : Grid Θ L} (h : Mutual G H)
  {X Y : Set (Ω × Θ)}

omit [Finite Ω] [MeasurableSingletonClass Ω] [CutOK L] in
lemma row_le (s : Set Ω) {i} (hi : i ∈ s) :
    H.cut (row X i) ⊓ G.cut (Ici i) ≤ acc G H s X :=
  le_iSup₂_of_le i hi le_rfl

omit [CutOK L] in
lemma acc_le {s : Set Ω} (hs : UpperEvent s) : acc G H s X ≤ G.cut s :=
  iSup₂_le fun i hi => inf_le_right.trans
    (G.cut_mono (ici i) hs fun _ h => hs.upper h hi)

include h

lemma rect_le_acc (s : Set Ω) (hX : UpperEvent X) {u : Set Θ} (hu : UpperEvent u) :
    ∀ t, UpperEvent t → t ⊆ s → t ×ˢ u ⊆ X →
      G.cut t ⊓ H.cut u ≤ acc G H s X := by
  refine UpperEvent.induction_finite (by simp) ?_
  intro t ht i _ _ _ ih sub sub'
  rw [h.left hu ht (ici i)]
  have hi : i ∈ t ∪ Ici i := .inr self_mem_Ici
  refine sup_le (ih (subset_union_left.trans sub)
    (fun _ h => sub' ⟨.inl h.1, h.2⟩)) ?_
  rw [inf_comm]
  exact (inf_le_inf (H.cut_mono hu (upper_row hX i) (fun _ h => sub' ⟨hi, h⟩)) le_rfl).trans
    (row_le s (sub hi))

lemma acc_rect {t : Set Ω} {u : Set Θ} (ht : UpperEvent t) (hu : UpperEvent u) :
    acc G H univ (t ×ˢ u) = G.cut t ⊓ H.cut u := by
  refine le_antisymm (iSup₂_le fun i _ => ?_)
    (rect_le_acc h univ (ht.prod hu) hu _ ht (subset_univ _) Subset.rfl)
  by_cases hi : i ∈ t
  · have : row (t ×ˢ u) i = u := Set.ext fun _ => ⟨And.right, fun h => ⟨hi, h⟩⟩
    rw [this, inf_comm]
    exact inf_le_inf (G.cut_mono (ici i) ht fun _ hj => ht.upper hj hi) le_rfl
  · have : row (t ×ˢ u) i = ∅ := eq_empty_of_forall_notMem fun _ h => hi h.1
    rw [this, H.cut_empty, bot_inf_eq]
    exact bot_le


omit [CutOK L] in
lemma acc_join (s : Set Ω) (hX : UpperEvent X) (hY : UpperEvent Y) :
    acc G H s (X ∪ Y) = acc G H s X ⊔ acc G H s Y := by
  have eq (i) : H.cut (row (X ∪ Y) i) ⊓ G.cut (Ici i) =
      (H.cut (row X i) ⊓ G.cut (Ici i)) ⊔ (H.cut (row Y i) ⊓ G.cut (Ici i)) :=
    h.right (ici i) (upper_row hX i) (upper_row hY i)
  refine le_antisymm (iSup₂_le fun i hi => ?_)
    (sup_le (iSup₂_le fun i hi => ?_) (iSup₂_le fun i hi => ?_))
  · rw [eq]
    exact sup_le_sup (row_le s hi) (row_le s hi)
  · exact le_sup_left.trans ((eq i).ge.trans (row_le s hi))
  · exact le_sup_right.trans ((eq i).ge.trans (row_le s hi))

/-- Inserting one row. Its intersection with everything so far can be computed exactly. -/
lemma insert_rk (s : Set Ω) (hs : UpperEvent s) (i)
    (he : s ∩ Ici i = Ioi i) (hu : s ∪ Ici i = s ∪ {i}) (hX : UpperEvent X) :
    rk (acc G H (s ∪ Ici i) X) = rk (acc G H s X)
      + rk (H.cut (row X i) ⊓ G.cut (Ici i))
      - rk (H.cut (row X i) ⊓ G.cut (Ioi i)) := by
  let A := acc G H s X
  let B := H.cut (row X i) ⊓ G.cut (Ici i)
  have join : A ⊔ B = acc G H (s ∪ Ici i) X := by
    rw [hu]
    refine le_antisymm
      (sup_le (iSup₂_le fun j hj => row_le _ (.inl hj)) (row_le _ (.inr rfl))) (iSup₂_le ?_)
    rintro j (hj | (rfl : j = i))
    · exact (row_le s hj).trans le_sup_left
    · exact le_sup_right
  have meet : A ⊓ B = H.cut (row X i) ⊓ G.cut (Ioi i) := by
    rw [← he]
    apply le_antisymm
    · rw [G.cut_inter hs (ici i)]
      exact le_inf (inf_le_right.trans inf_le_left)
        (le_inf (inf_le_left.trans (acc_le hs)) (inf_le_right.trans inf_le_right))
    · refine le_inf ?_ (inf_le_inf le_rfl
        (G.cut_mono (hs.inter (ici i)) (ici i) inter_subset_right))
      rw [inf_comm]
      apply rect_le_acc h s hX (upper_row hX i) _ (hs.inter (ici i)) inter_subset_left
      exact fun ⟨_, y⟩ hx => hX.upper (a := (i, y)) ⟨hx.1.2, le_rfl⟩ hx.2
  rw [← join, ← meet, eq_sub_iff_add_eq, rk_sup_add_rk_inf]

lemma acc_modular (hX : UpperEvent X) (hY : UpperEvent Y) :
    ∀ s, UpperEvent s →
      rk (acc G H s (X ∪ Y)) + rk (acc G H s (X ∩ Y)) =
        rk (acc G H s X) + rk (acc G H s Y) := by
  refine UpperEvent.induction_finite (by simp [acc]) ?_
  intro s hs i _ he hu ih
  rw [insert_rk h s hs i he hu (hX.union hY), insert_rk h s hs i he hu (hX.inter hY),
    insert_rk h s hs i he hu hX, insert_rk h s hs i he hu hY]
  have m {t} (ht : UpperEvent t) :
      rk (H.cut (row (X ∪ Y) i) ⊓ G.cut t) + rk (H.cut (row (X ∩ Y) i) ⊓ G.cut t) =
        rk (H.cut (row X i) ⊓ G.cut t) + rk (H.cut (row Y i) ⊓ G.cut t) :=
    (H.compatible_iff _).mp (h.right ht) (upper_row hX i) (upper_row hY i)
  linarith only [ih, m (ici i), m (ioi i)]

/-- Finite joint grid via its values on rectangles. -/
public theorem exists_joint_rect_finite [Finite Θ] [MeasurableSingletonClass Θ] :
    ∃ K : Grid (Ω × Θ) L, ∀ t u, UpperEvent t → UpperEvent u →
      K.cut (t ×ˢ u) = G.cut t ⊓ H.cut u := by
  have e : acc G H univ ∅ = ⊥ := by simpa using acc_rect h .empty .empty
  have u : acc G H univ univ = ⊤ := by simpa using acc_rect h .univ .univ
  obtain ⟨K, hk⟩ := exists_of_finite_cuts _ e u
    (fun _ _ => acc_join h univ) (fun _ _ hs ht => acc_modular h hs ht _ .univ)
  exact ⟨K, fun _ _ hs ht => (hk _ (hs.prod ht)).trans (acc_rect h hs ht)⟩

end OAI.NumberTheory.Langlands.Grid
