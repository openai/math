module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Split

public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary

open AlgebraicGeometry Scheme IdealSheafData Scheme.Hom

universe u

variable {X : Scheme.{u}}
    {k : Type u} [Field k]
    {f : X ⟶ Sp k}
    {ι : Type*} [Fintype ι] {D : ι → X.IdealSheafData}

variable [CompactSpace X]

lemma prod_unfold (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧
      (∏ i, D i) = ∏ j, E j := by
  classical
  obtain ⟨n, E, p, hs, hir, hspl⟩ := h.split
  refine ⟨n, E, hs, hir, ?_⟩
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.prod_congr rfl (fun i _ => hspl.prod i _ (by simp))

lemma le_prod_of_support (h : f.SNC D) {I : X.IdealSheafData}
    (hI : (∏ i, D i).support ≤ I.support) :
    I ≤ ∏ i, D i := by
  obtain ⟨n, E, hs, hir, eq⟩ := prod_unfold h
  rw [eq] at hI ⊢
  have := hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hpow : (∏ j, E j ^ 1) = ∏ j, E j := by simp
  rw [← hpow, (hs.cartierLabels hir).le_prod_pow_iff]
  intro j
  have hj := (hs.cartierLabels hir).generic j
  have hp := colength_pos.mpr (hI (mem_support_prod.mpr ⟨j,Finset.mem_univ _,hj.mem⟩))
  simpa using Order.one_le_iff_ne_zero.mpr hp.ne'

lemma prod_reduced (h : f.SNC D) :
    IsReduced (∏ i, D i).subscheme := by
  set J := ∏ i, D i
  have e : J = vanishingIdeal J.support := by
    apply le_antisymm
    · exact le_iff_support.mpr le_rfl
    · exact le_prod_of_support h le_rfl
  rw [e]
  infer_instance

lemma prod_eq_iInf (h : f.SNC D) : (∏ i, D i) = ⨅ i, D i := by
  have := h.reduced_label
  apply le_antisymm
  · exact le_iInf fun i => le_iff_support.mpr
      (fun x hx => mem_support_prod.mpr ⟨i,Finset.mem_univ _,hx⟩)
  · apply le_prod_of_support h
    intro x hx
    obtain ⟨i, -, hi⟩ := mem_support_prod.mp hx
    exact (le_iff_support.mp (iInf_le D i)) hi

omit [CompactSpace X] in
lemma pair_boundary (h : f.SNC D)
    {A B : X.IdealSheafData} (he : A * B = ∏ i, D i)
    {U : Scheme.{u}} [CompactSpace U] (j : U ⟶ X)
    [IsOpenImmersion j] (hj : ∀ x, j x ∉ A.support) :
    (j ≫ f).SNC (fun i => (D i).comap j) ∧
    B.comap j = ⨅ i, (D i).comap j := by
  have hj' : A.comap j = 1 := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    exact bot_unique (fun x hx => (hj x hx).elim)
  refine ⟨h.precomp j, ?_⟩
  rw [← prod_eq_iInf (h.precomp j), ← comap_prod, ← he, comap_mul, hj', one_mul]

open IsLocalRing

omit [CompactSpace X] in
lemma snc_iff_jets [PerfectField k] [Smooth f] :
    f.SNC D ↔
    ∀ x : X, ∃ z : active x D → maximalIdeal (X.Os x),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(z i).val} := by
  constructor
  · intro h x
    obtain ⟨z,hz,he⟩ := h.coord x
    have hx (i) := ((mem_support_iff_stalk_le _).mp i.property)
      ((he i).ge (Ideal.subset_span rfl))
    exact ⟨fun i => ⟨_,hx i⟩, ((f.smoothAt x).coord_iff_jet _).mp hz, he⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian f
    refine ⟨inferInstance, inferInstance, fun i => fg (D i), fun x => ?_⟩
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨_, ((f.smoothAt x).coord_iff_jet z).mpr hz, he⟩

end OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
