module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.StructureDefs

/-!
# Free polynomial variables

Combining variable families along towers of tensor subcategories.
Zorn reduction: to get polynomiality it suffices to do one small
step at a time.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {p q d : Pred K I}

lemma periodRing_iSup {ι : Sort*} (q : ι → Pred K I) :
    periodRing (⨆ i, q i) = ⨆ i, (q i).periodRing := by
  refine le_antisymm ?_ (iSup_le fun i => periodRing_mono (le_iSup q i))
  rw [periodRing_le_iff]
  intro n _ _ X hX
  obtain ⟨i, hi⟩ := (iSup_iff _ _).mp hX
  exact (matrixAlg_le_periodRing hi).trans (le_iSup (fun i => (q i).periodRing) i)

namespace Variables

variable {s t : Set ℂ}

lemma mk' (hai : AlgebraicIndependent q.periodField ((↑) : s → ℂ))
    (hr : p.periodRing = q.periodRing ⊔ Algebra.adjoin K s) :
    Variables q p s where
  algebraicIndependent := hai
  ring := hr
  field := by
    apply eq_of_forall_ge_iff
    intro F
    rw [sup_le_iff, periodField, periodField, hr]
    simp only [IntermediateField.adjoin_le_iff]
    exact ((show _ ≤ F.toSubalgebra ↔ _ from sup_le_iff)).trans
      (and_congr Iff.rfl Algebra.adjoin_le_iff)

lemma subset_field (h : Variables q p s) : s ⊆ (p.periodField : Set ℂ) := by
  rw [h.field]
  exact (IntermediateField.subset_adjoin K s).trans (show IntermediateField.adjoin K s ≤ q.periodField ⊔ _ from le_sup_right)

lemma refl (p : Pred K I) : Variables p p ∅ :=
  .mk' algebraicIndependent_empty_type (by simp)

private lemma join_ai {F E : IntermediateField K ℂ} (le : F ≤ E)
    (hs : AlgebraicIndependent F ((↑) : s → ℂ))
    (hsu : s ⊆ (E : Set ℂ))
    (ht : AlgebraicIndependent E ((↑) : t → ℂ)) :
    AlgebraicIndependent F ((↑) : ↥(s ∪ t) → ℂ) := by
  let := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower F E ℂ := .of_algebraMap_eq fun _ => rfl
  refine (hs.sumElim_of_tower ?_ ht).to_subtype_range' ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, hsu x.2⟩, rfl⟩
  · simp [Set.union_comm]

lemma trans (h : Variables d q s) (k : Variables q p t) : Variables d p (s ∪ t) := by
  have le : d.periodField ≤ q.periodField := le_sup_left.trans h.field.ge
  exact mk' (join_ai le h.algebraicIndependent h.subset_field k.algebraicIndependent)
    (by rw [k.ring, h.ring, sup_assoc, Algebra.adjoin_union])

lemma iSup {ι : Type*} [Nonempty ι] {d : ι → Pred K I} {s : ι → Set ℂ}
    (hd : Directed (· ⊆ ·) s)
    (h : ∀ i, Variables q (d i) (s i)) : Variables q (⨆ i, d i) (⋃ i, s i) := by
  refine mk' (algebraicIndependent_iUnion_of_directed hd
    (fun i => (h i).algebraicIndependent)) ?_
  rw [periodRing_iSup, Algebra.adjoin_iUnion, sup_iSup]
  exact iSup_congr fun i => (h i).ring

lemma pushout (h : Variables (p ⊓ q) p s) (hpq : Intersect p q) :
    Variables q (Generate (p ⊔ q)) s := by
  apply mk'
  · exact hpq.field_ld.algebraicIndependent_left h.algebraicIndependent
      (fun i => h.subset_field i.property)
  · rw [← hpq.ring_sup, h.ring, sup_right_comm,
      sup_eq_right.mpr (periodRing_mono inf_le_right)]

end Variables

lemma exists_variables_of_step (hq : q.TensorClosed) (hle : q ≤ p)
    (step : ∀ d : Pred K I, d.TensorClosed → q ≤ d → d < p →
      ∃ e : Pred K I, e.TensorClosed ∧ d < e ∧ e ≤ p ∧ ∃ s, Variables d e s) :
    ∃ s, Variables q p s := by
  let S : Set (Pred K I × Set ℂ) :=
    { x | x.1.TensorClosed ∧ x.1 ≤ p ∧ Variables q x.1 x.2 }
  have ih : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc hd y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    let f := Prod.fst ∘ (Subtype.val : c → _)
    let g := Prod.snd ∘ (Subtype.val : c → _)
    have h := hd.directedOn.directed_val
    have hf : Directed (· ≤ ·) f := h.mono_comp _ fun _ _ e => e.1
    have hg : Directed (· ⊆ ·) g := h.mono_comp _ fun _ _ e => e.2
    exact ⟨(⨆ i, f i, ⋃ i, g i),
      ⟨tensorClosed_iSup_of_directed (fun i => (hc i.2).1) hf,
        iSup_le (fun i => (hc i.2).2.1),
        Variables.iSup hg (fun i => (hc i.2).2.2)⟩,
      fun z hz => ⟨le_iSup f ⟨z,hz⟩, Set.subset_iUnion g ⟨z,hz⟩⟩⟩
  obtain ⟨⟨d, s⟩, ⟨hqd, -⟩, ⟨hd, hdp, hv⟩, hmax⟩ :=
    zorn_le_nonempty₀ S ih (q, ∅) ⟨hq, hle, .refl q⟩
  rcases lt_or_eq_of_le hdp with hlt | heq
  · obtain ⟨e, he, hde, hep, t, ht⟩ := step d hd hqd hlt
    exact (hde.not_ge (hmax (show (e, s ∪ t) ∈ S from ⟨he, hep, hv.trans ht⟩)
      ⟨hde.le, Set.subset_union_left⟩).1).elim
  · exact ⟨s, heq ▸ hv⟩

private lemma restrict_ai {A : Subalgebra K ℂ} {F : IntermediateField K ℂ}
    (hle : A ≤ F.toSubalgebra) {s : Set ℂ} (hs : AlgebraicIndependent F ((↑) : s → ℂ)) :
    AlgebraicIndependent A ((↑) : s → ℂ) := by
  let : Algebra A F := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A F ℂ := .of_algebraMap_eq fun _ => rfl
  exact hs.restrictScalars (Subalgebra.inclusion_injective hle)

variable {h : HT → I}

/-- Availability of variable families for relative extensions above pure. -/
@[expose] def FreeAbovePure (p : Pred K I) (h : HT → I) : Prop :=
  ∀ {q d : Pred K I}, q.TensorClosed → d.TensorClosed → d.purePart h ≤ q → q ≤ d → d ≤ p →
    ∃ s, Variables q d s

lemma FreeAbovePure.polynomiality (hf : FreeAbovePure p h) (hint : p.HasIntersection)
    (hpp : (p.purePart h).TensorClosed) : p.Polynomiality h where
  relative {q d} hq hd hqd hdp := by
    have hp : (d.purePart h).TensorClosed := inf_purePart_of_le h hdp ▸ hd.inf hpp
    have hi := hint.intersect hq hp (hqd.trans hdp) ((purePart_le d h).trans hdp)
    refine ⟨inf_purePart_of_le h hqd ▸ hi.ring_ld, ?_⟩
    obtain ⟨s, hs⟩ := hf (tensorClosed_generate (q ⊔ d.purePart h)) hd
      (le_sup_right.trans (le_generate _)) (generate_le (sup_le hqd (purePart_le d h)) hd) hdp
    rw [hi.ring_sup]
    exact ⟨s, restrict_ai (periodRing_le_periodField _) hs.algebraicIndependent, hs.ring⟩
  absolute := hf hpp hint.tensor_closed le_rfl (purePart_le p h) le_rfl

lemma FreeAbovePure.tower (hf : FreeAbovePure p h) (d : ℕ → Pred K I)
    (hd : ∀ c, (d c).TensorClosed) (h0 : d 0 = p.purePart h) (hm : Monotone d)
    (he : ⨆ c, d c = p) :
    ∃ s : ℕ → Set ℂ, Monotone s ∧ s 0 = ∅ ∧ Variables (p.purePart h) p (⋃ c, s c) ∧
      ∀ c, Variables (p.purePart h) (d c) (s c) := by
  have step (c : ℕ) : ∃ s, Variables (d c) (d (c+1)) s := by
    have hle := (le_iSup d (c+1)).trans he.le
    exact hf (hd _) (hd _)
      ((mono_purePart h hle).trans (h0.ge.trans (hm c.zero_le))) (hm c.le_succ) hle
  choose t ht using step
  let s : ℕ → Set ℂ := Nat.rec ∅ (fun c x => x ∪ t c)
  have hs : Monotone s := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hv (c) : Variables (p.purePart h) (d c) (s c) := by
    induction c with
    | zero => rw [h0]; exact .refl _
    | succ c ih => exact ih.trans (ht c)
  have hl := Variables.iSup hs.directed_le hv
  rw [he] at hl
  exact ⟨s, hs, rfl, hl, hv⟩

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
