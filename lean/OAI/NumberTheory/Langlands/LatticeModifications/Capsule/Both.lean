module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon

/-!
# Simultaneous quotes
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Filter
open scoped Classical

universe u
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} {x y : Capsule C sites} {s : Set (Σ i, sites i)}
  {l l' : ∀ i, Finset (sites i)}

lemma ListOK.both (h : x.ListOK U s l) (h' : x.ListOK U s l') :
    x.ListOK U s (fun i => l i ∪ l' i) where
  card := by
    obtain ⟨k,hk⟩ := h.card
    obtain ⟨k',hk'⟩ := h'.card
    refine ⟨k+k', ?_⟩
    filter_upwards [hk,hk'] with i hi hi'
    rw [add_mul]
    apply le_trans _ (add_le_add hi hi')
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le ..) (x.mass_pos i).le
  sub := by
    filter_upwards [h.sub,h'.sub] with i hi hi' a ha
    exact (Finset.mem_union.mp ha).elim (hi _) (hi' _)

variable [Serre.Available.{u}] {v : Viewport U}

lemma ListOK.has_quote (h : x.ListOK U s l) (hv : x.Valid U) (v : Viewport U) (a : ℝ) :
    ∃ q, x.Quote v s a q l := by
  let t := {z : Σ i, sites i | z.2 ∈ l z.1}

  have w : (x.book hv v).Writes t :=
    (lists_iff hv v).mpr ⟨l, ⟨h.card,.of_forall fun _ _ => id⟩,.of_forall fun _ _ => Iff.rfl⟩
  refine ⟨_,h, ((x.book hv v).shows_take ((x.book hv v).book.files_tab w a)).congr ?_⟩
  refine .of_forall (fun i => ?_)
  rw [(x.book hv v).basket_eq _ (l i)]
  · exact Finset.sup_congr rfl (fun z hz => congrArg (x.item v i z)
      (Set.indicator_of_mem (show (⟨i,z⟩ : Σ i, sites i) ∈ t from hz) _))
  · intro z hz
    by_contra h
    rw [Set.indicator_of_notMem (show (⟨i,z⟩ : Σ i, sites i) ∉ t from h)] at hz
    exact lt_irrefl _ hz

lemma Quote.expand {a u} (h : x.Quote v s a u l)
    (hv : x.Valid U) (h' : x.ListOK U s l') (le : ∀ i, l i ⊆ l' i) :
    ∃ u', x.Quote v s a u' l' ∧ u ≤ u' := by
  obtain ⟨q,hq⟩ := h'.has_quote hv v a
  exact ⟨q,hq,h.shows.mono hq.shows (.of_forall fun i => Finset.sup_mono (le i))⟩

/-- Approximate two different sales (on a common set) using a common list. -/
lemma sold_both [U.CI] {hx : x.Valid U} {hy : y.Valid U}
    (ok : ∀ l, x.ListOK U s l ↔ y.ListOK U s l)
    {a b u z} (hu : x.Sold hx v s a u) (hz : y.Sold hy v s b z)
    {ε} (he : 0 < ε) :

    ∃ l u' z',
      x.Quote v s a u' l ∧ u' ≤ u ∧ gap u u' < ε ∧
      y.Quote v s b z' l ∧ z' ≤ z ∧ gap z z' < ε := by
  obtain ⟨l,_,q,g⟩ := Sold.approx hu he
  obtain ⟨l',_,q',g'⟩ := Sold.approx hz he
  have h := q.toListOK.both ((ok _).mpr q'.toListOK)
  obtain ⟨_,p,le⟩ := q.expand hx h (fun _ => Finset.subset_union_left)
  obtain ⟨_,p',le'⟩ := q'.expand hy ((ok _).mp h) (fun _ => Finset.subset_union_right)
  exact ⟨_,_,_,p,p.le hu.covers,(gap_anti_right le _).trans_lt g,
    p',p'.le hz.covers,(gap_anti_right le' _).trans_lt g'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
