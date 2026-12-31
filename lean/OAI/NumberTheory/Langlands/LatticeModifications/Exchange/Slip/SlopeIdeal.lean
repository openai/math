module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.Slant

/-!
# Making an open ideal principal

Use binary strict domains for perfected functions. A generator is
chosen among the list (which includes at least one analytic unit).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}

lemma slant_pair (a b : A.ball) (ha : IsUnit a.val) :
    A.Locally fun _ f => map f a ∣ map f b ∨ map f b ∣ map f a := by
  obtain ⟨r,h⟩ := ha.dvd (a := b.val)
  refine (slant r).mono ?_
  rintro B f (g | ⟨s,gs,e⟩)
  · exact .inl ⟨⟨_,g⟩, Subtype.ext (by
      change Ban.map f b.val = _
      rw [h,map_mul]
      rfl)⟩
  · exact .inr ⟨⟨_,gs⟩, Subtype.ext (by
      change _ = Ban.map f b.val * s
      rw [h,map_mul,mul_assoc,e,mul_one]
      rfl)⟩

lemma winner (t : A.ball) (ht : IsUnit t.val) {s : Set A.ball} (hs : s.Finite) :
    A.Locally fun _ f => ∃ a ∈ insert t s, ∀ b ∈ insert t s, map f a ∣ map f b := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact .self ⟨t, by simp⟩
  | @insert b s _ _ ih =>
    refine ih.bind ?_
    rintro B f ⟨a,ha,w⟩
    have u : IsUnit (map f a).val :=
      isUnit_of_dvd_unit (map_dvd ((unitBall _).subtype) (w t (by simp))) (ht.map (Ban.map f))
    refine (slant_pair _ (map f b) u).mono ?_
    intro D g
    simp only [map_comp,Set.insert_comm t b]
    rintro (h|h)
    · exact ⟨a,.inr ha,Set.forall_mem_insert.mpr ⟨h,fun _ hx => map_dvd _ (w _ hx)⟩⟩
    · exact ⟨b,.inl rfl,Set.forall_mem_insert.mpr ⟨dvd_rfl,fun _ hx =>
        h.trans (map_dvd _ (w _ hx))⟩⟩

lemma champion (t : A.ball) (ht : IsUnit t.val) {s : Set A.ball} (hs : s.Finite) :
    A.Locally fun _ f => ∃ a ∈ insert t s,
      (Ideal.span (insert t s)).map (map f) = Ideal.span {map f a} :=
  (winner t ht hs).mono fun _ _ ⟨a,ha,h⟩ => ⟨a,ha,by
    rw [Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.singleton_subset_iff.mpr
      ⟨_,ha,rfl⟩))
    rintro _ ⟨x,hx,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h x hx)⟩

lemma loc_unit (t : A.ball) (ht : IsUnit t.val) (small : ‖t‖ < 1)
    (s : Set A.ball) (hs : ∀ I : Ideal A.ball, I.IsPrime → t ∈ I → ∃ x ∈ s, x ∉ I) :
    A.Locally fun _ f => ∃ x ∈ s, IsUnit (map f x) := by
  have w : Ideal.span (insert t s) = ⊤ := by
    by_contra k
    obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _ k
    obtain ⟨x,hx,j⟩ := hs I hI.isPrime (h (Ideal.subset_span (.inl rfl)))
    exact j (h (Ideal.subset_span (.inr hx)))
  obtain ⟨v,hv,h⟩ := Submodule.mem_span_finite_of_mem_span (R:=A.ball) ((Ideal.eq_top_iff_one _).mp w)
  have z : Ideal.span (insert t (v : Set A.ball)) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.span_mono (Set.subset_insert ..) h)
  refine (champion t ht v.finite_toSet).mono ?_
  rintro B f ⟨a,ha,e⟩
  rw [z,Ideal.map_top] at e
  have u := Ideal.span_singleton_eq_top.mp e.symm
  have ne : a ≠ t := by
    rintro rfl
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp u
    have bad : ‖map f a * c‖ < 1 := (norm_mul_le ..).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) c.2).trans_lt
        ((Ban.norm_map_le f _).trans_lt small))
    simp [hc] at bad
  exact ⟨_,(hv (ha.resolve_left ne)).resolve_left ne,u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
