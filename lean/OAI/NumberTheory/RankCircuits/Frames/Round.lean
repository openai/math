module

public import OAI.NumberTheory.RankCircuits.Frames.Volume

/-!
# Rounding high mass regions to uniform lists

Round the relative mass of each small cell down to multiples of
`1/N`. Under any measure-preserving transport, similarly round down
the joint distribution across pairs of cells. This yields a partial
matching, and we arbitrarily complete it to a permutation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory

namespace Round

variable {X I : Type*} [MeasurableSpace X] [Fintype I]
variable (m : Measure X) (c : ℝ)

private def amt (S : Set X) := ⌊c * m.real S⌋₊
private abbrev tickets (S : I → Set X) := (i : I) × Fin (amt m c (S i))



omit [Fintype I] in
private theorem witness {S : I → Set X} (t : tickets m c S) : (S t.1).Nonempty := by
  by_contra h
  have lt := t.2.isLt
  simp [amt,Set.not_nonempty_iff_eq_empty.mp h] at lt

variable [IsFiniteMeasure m]

private theorem count_upper (hc : 0 ≤ c) {S : I → Set X} (hs : ∀ i, MeasurableSet (S i))
    (d : Pairwise (Function.onFun Disjoint S)) :
    (Fintype.card (tickets m c S) : ℝ) ≤ c * m.real (⋃ i, S i) := by
  rw [measureReal_iUnion_fintype d hs, Finset.mul_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin,Nat.cast_sum]
  exact Finset.sum_le_sum fun _ _ => Nat.floor_le (mul_nonneg hc measureReal_nonneg)

private theorem count_lower {S : I → Set X} (hs : ∀ i, MeasurableSet (S i))
    (d : Pairwise (Function.onFun Disjoint S)) :
    c * m.real (⋃ i, S i) - Fintype.card I ≤ Fintype.card (tickets m c S) := by
  rw [measureReal_iUnion_fintype d hs, Finset.mul_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin,Nat.cast_sum]
  rw [show (Fintype.card I : ℝ) = ∑ _ : I, (1:ℝ) from by simp, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => (Nat.sub_one_lt_floor _).le

omit [Fintype I] in
private theorem pack (hc : 0 ≤ c) {S : I → Set X} (hs : ∀ i, MeasurableSet (S i))
    {J : Type*} [Fintype J] {B : J → Set X} (hb : ∀ j, MeasurableSet (B j))
    (d : Pairwise (Function.onFun Disjoint B)) (p : J → I)
    {T : X → X} (hT : MeasurePreserving T m m) (sub : ∀ j, B j ⊆ T ⁻¹' S (p j)) :
    ∃ f : tickets m c B ↪ tickets m c S, ∀ t, (f t).1 = p t.1 := by
  classical
  let block i (j : {j // p j = i}) := B j
  have packs i : Nonempty (tickets m c (block i) ↪ Fin (amt m c (S i))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    apply Nat.le_floor
    apply (count_upper m c hc (S := block i) (fun _ => hb _)
      (fun _ _ ne => d (fun e => ne (Subtype.ext e)))).trans
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← hT.measureReal_preimage (hs i).nullMeasurableSet]
    exact measureReal_mono (Set.iUnion_subset fun j => by simpa [j.property] using sub j)
  let packAll : ((i : I) × tickets m c (block i)) ↪ tickets m c S :=
    ⟨fun t => ⟨t.1,(packs t.1).some t.2⟩, by
      rintro ⟨i,x⟩ ⟨j,y⟩ e
      obtain ⟨rfl,he⟩ := Sigma.mk.inj_iff.mp e
      exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq ((packs i).some.injective (eq_of_heq he))⟩⟩
  let forget : ((i : I) × tickets m c (block i)) → tickets m c B :=
    fun t => ⟨t.2.1.val,t.2.2⟩
  let lift : tickets m c B ↪ ((i : I) × tickets m c (block i)) :=
    ⟨fun t => ⟨p t.1, ⟨t.1,rfl⟩, t.2⟩, fun _ _ e => congrArg forget e⟩
  exact ⟨lift.trans packAll, fun _ => rfl⟩

theorem sample {D : Set X} {S : I → Set X} (hs : ∀ i, MeasurableSet (S i))
    (d : Pairwise (Function.onFun Disjoint S)) (cover : (⋃ i, S i) = D)
    (pos : 0 < m.real Set.univ) (e : ℝ) (lt : e < 1)
    (high : (1-e)*m.real Set.univ ≤ m.real D) (N : ℕ) :
    ∃ f : Fin N → X, (∀ k, f k ∈ D) ∧ ∀ T : X → X, MeasurePreserving T m m →
      ∃ σ : Equiv.Perm (Fin N), ∃ good : Set (Fin N),
        (1-2*e)*N - (Fintype.card I : ℝ)^2 ≤ Nat.card good ∧
        ∀ k ∈ good, ∃ x i j, x ∈ S i ∧ f k ∈ S i ∧ T x ∈ S j ∧ f (σ k) ∈ S j := by
  classical
  let c := N / m.real Set.univ
  have hc : 0 ≤ c := by unfold c; positivity
  have norm : c*m.real Set.univ = N := div_mul_cancel₀ _ pos.ne'
  obtain ⟨slot⟩ : Nonempty (tickets m c S ↪ Fin N) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    exact (count_upper m c hc hs d).trans
      ((mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hc).trans_eq norm)
  have ne : D.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no,measureReal_empty] at high
    exact (mul_pos (sub_pos.mpr lt) pos).not_ge high
  have assign (t : tickets m c S) : ∃ x : D, x.val ∈ S t.1 := by
    obtain ⟨x,h⟩ := witness m c t
    exact ⟨⟨x,cover ▸ Set.mem_iUnion.mpr ⟨_,h⟩⟩,h⟩
  choose g mem using assign
  let f : Fin N → D := Function.extend slot g (fun _ => ⟨_,ne.choose_spec⟩)
  have fm t : (f (slot t)).val ∈ S t.1 := by
    unfold f; rw [slot.injective.extend_apply]; exact mem t
  refine ⟨fun k => f k,fun k => (f k).property,?_⟩
  intro T hT
  let B (p : I × I) := S p.1 ∩ T ⁻¹' S p.2
  have hb p : MeasurableSet (B p) := (hs _).inter ((hs _).preimage hT.measurable)
  have uniq {i j} {x} (hi : x ∈ S i) (hj : x ∈ S j) : i = j :=
    Classical.byContradiction fun hij => Set.disjoint_left.mp (d hij) hi hj
  have dj : Pairwise (Function.onFun Disjoint B) := fun _ _ n =>
    Set.disjoint_left.mpr fun _ h k => n (Prod.ext (uniq h.1 k.1) (uniq h.2 k.2))
  obtain ⟨a,ea⟩ := pack m c hc hs hb dj Prod.fst (.id m) (fun _ => Set.inter_subset_left)
  obtain ⟨b,eb⟩ := pack m c hc hs hb dj Prod.snd hT (fun _ => Set.inter_subset_right)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _
    (slot.injective.comp a.injective) (slot.injective.comp b.injective)
  refine ⟨σ, Set.range (a.trans slot), ?_, ?_⟩
  · have mD : MeasurableSet D := cover ▸ MeasurableSet.iUnion hs
    have sub : D ∩ T ⁻¹' D ⊆ ⋃ p, B p := by
      rw [← cover]
      rintro x ⟨h,k⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp k
      exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩

    have bound : (1-2*e)*N ≤ c*m.real (⋃ p, B p) := by
      rw [← norm,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hc
      apply le_trans _ (measureReal_mono sub)
      apply inter_high mD high
      rwa [hT.measureReal_preimage mD.nullMeasurableSet]
    rw [← Nat.card_congr (Equiv.ofInjective _ (a.trans slot).injective),Nat.card_eq_fintype_card]
    apply le_trans _ (count_lower m c hb dj)
    rw [Fintype.card_prod,Nat.cast_mul,sq]
    exact sub_le_sub bound le_rfl
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,h⟩ := witness m c t
    have step : σ (a.trans slot t) = slot (b t) := hσ t
    refine ⟨x,t.1.1,t.1.2,h.1, ?_,h.2,?_⟩
    · rw [← ea t]; exact fm (a t)
    · rw [step, ← eb t]; exact fm _

end Round
end OAI.NumberTheory.RankCircuits.Frames
