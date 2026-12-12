module

public import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.Localization.Finiteness

/-! # Bases respecting a lattice

Given a lattice over a PID (especially integral Betti cohomology
inside rational Betti cohomology), we say a basis of the vector space
`RespectsLattice` if it's also a basis of the lattice.

We show existence, including bases adapted to two-step flags as used
for measurement.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence
open Module Submodule Function Set

variable {R K E : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup E] [Module R E] [Module K E] [IsScalarTower R K E]
  {ι : Type*}

/-- The basis generates the specified lattice. -/
def RespectsLattice (L : Submodule R E) (b : Basis ι K E) : Prop :=
  span R (range b) = L

namespace RespectsLattice

variable {L : Submodule R E} {b : Basis ι K E}

omit [Algebra R K] [IsScalarTower R K E] in
lemma mem (h : RespectsLattice L b) (i : ι) : b i ∈ L := by
  rw [← h]
  exact subset_span (mem_range_self i)

omit [Algebra R K] [IsScalarTower R K E] in
lemma reindex (h : RespectsLattice L b) {κ : Type*} (e : ι ≃ κ) :
    RespectsLattice L (b.reindex e) := by
  simpa [RespectsLattice, Basis.coe_reindex, range_comp] using h

end RespectsLattice

variable [IsDomain R] [IsFractionRing R K]

lemma RespectsLattice.mem_iff {L : Submodule R E} {b : Basis ι K E}
    (h : RespectsLattice L b) {x : E} : x ∈ L ↔ ∀ i, b.repr x i ∈ range (algebraMap R K) := by
  rw [← h]
  exact b.mem_span_iff_repr_mem _ _

variable [IsPrincipalIdealRing R]

lemma exists_respectsLattice (L : Submodule R E) (h : L.IsLattice K) :
    ∃ n : ℕ, ∃ b : Basis (Fin n) K E, RespectsLattice L b := by
  let b := finBasis R L
  exact ⟨_, b.extendOfIsLattice K, by
    unfold RespectsLattice
    have : ⇑(b.extendOfIsLattice K) = L.subtype ∘ b := by ext; simp
    rw [this, range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]⟩

variable {F : Type*} [AddCommGroup F] [Module R F] [Module K F] [IsScalarTower R K F]

omit [IsDomain R] in
lemma isLattice_comap (L : Submodule R E) (h : L.IsLattice K)
    (f : F →ₗ[K] E) (hf : Injective f) : (L.comap (f.restrictScalars R)).IsLattice K where
  fg := by
    rw [← Module.Finite.iff_fg]
    apply Module.Finite.of_injective ((f.restrictScalars R).restrict (q := L) (fun _ ↦ id))
    exact fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  span_eq_top := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K
      (L : Set E) (f x) (by rw [h.span_eq_top]; trivial)
    rw [← Submodule.smul_mem_iff _ (IsLocalization.map_units K t).ne_zero]
    apply subset_span
    change f (_ • x) ∈ L
    rw [map_smul]
    simpa only [Submodule.span_eq, Submonoid.smul_def, algebraMap_smul] using ht

omit [IsDomain R] [IsFractionRing R K] [IsPrincipalIdealRing R] in
lemma isLattice_map (L : Submodule R E) (h : L.IsLattice K)
    (f : E →ₗ[K] F) (hf : Surjective f) : (L.map (f.restrictScalars R)).IsLattice K where
  fg := h.fg.map _
  span_eq_top := by
    change span K (f '' (L : Set E)) = ⊤
    rw [← map_span, h.span_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

lemma extend_respectsLattice (L : Submodule R E) (h : L.IsLattice K)
    {V : Submodule K E} (b : Basis ι K V)
    (hb : RespectsLattice (L.comap (V.subtype.restrictScalars R)) b) :
    ∃ n : ℕ, ∃ c : Basis (ι ⊕ Fin n) K E, RespectsLattice L c ∧ c ∘ Sum.inl = V.subtype ∘ b := by
  obtain ⟨n, d, hd⟩ := exists_respectsLattice _ (isLattice_map L h V.mkQ V.mkQ_surjective)
  choose f hf hf' using fun i ↦ mem_map.mp (hd.mem i)
  let e := Sum.elim ((V.subtype.restrictScalars R) ∘ b) f
  have eInd : LinearIndependent K e := by
    refine b.linearIndependent.sumElim_of_quotient f ?_
    exact (show Submodule.Quotient.mk ∘ f = d from funext hf') ▸ d.linearIndependent
  have eSpan : span R (range e) = L := by
    have le : span R (range f) ≤ L := span_le.mpr (range_subset_iff.mpr hf)
    have key := congrArg (comap (V.mkQ.restrictScalars R))
      (show (span R (range f)).map (V.mkQ.restrictScalars R) = L.map _ from by
        rw [map_span, ← range_comp, show (V.mkQ.restrictScalars R) ∘ f = d from funext hf']
        exact hd)
    rw [comap_map_eq, comap_map_eq, LinearMap.ker_restrictScalars, ker_mkQ] at key
    unfold e
    rw [Set.Sum.elim_range, span_union, range_comp, ← map_span, hb, map_comap_eq,
      LinearMap.range_restrictScalars, range_subtype, sup_comm, ← sup_inf_assoc_of_le _ le,
      key, inf_eq_right.mpr le_sup_left]
  have eTop : ⊤ ≤ span K (range e) := by
    rw [← span_span_of_tower R, eSpan, h.span_eq_top]
  refine ⟨n, Basis.mk eInd eTop, ?_, ?_⟩
  · simpa [RespectsLattice] using eSpan
  · rw [Basis.coe_mk]
    rfl

lemma exists_respectsLattice_submodule (L : Submodule R E) (h : L.IsLattice K)
    (U : Submodule K E) :
    ∃ u f : ℕ, ∃ b : Basis (Fin u ⊕ Fin f) K E,
      RespectsLattice L b ∧ span K (range (b ∘ Sum.inl)) = U := by
  obtain ⟨u, b, hb⟩ := exists_respectsLattice _ (isLattice_comap L h U.subtype U.injective_subtype)
  obtain ⟨f, c, hc, cb⟩ := extend_respectsLattice L h b hb
  exact ⟨u, f, c, hc, by rw [cb, range_comp, ← map_span, b.span_eq,
    Submodule.map_top, range_subtype]⟩

lemma exists_respectsLattice_flag (L : Submodule R E) (h : L.IsLattice K)
    {U V : Submodule K E} (huv : U ≤ V) :
    ∃ u f t : ℕ, ∃ b : Basis (Fin u ⊕ Fin f ⊕ Fin t) K E,
      RespectsLattice L b ∧ span K (range (b ∘ Sum.inl)) = U ∧
        U ⊔ span K (range (b ∘ Sum.inr ∘ Sum.inr)) = V := by
  obtain ⟨u, t, b, hb, bu⟩ := exists_respectsLattice_submodule _
    (isLattice_comap L h V.subtype V.injective_subtype) (U.comap V.subtype)
  obtain ⟨f, c, hc, cb⟩ := extend_respectsLattice L h b hb
  refine ⟨u, f, t, _, hc.reindex ((Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (.refl _) (Equiv.sumComm _ _))), ?_⟩
  rw [Basis.coe_reindex]
  have h₁ : span K (range ((c ∘ Sum.inl) ∘ Sum.inl)) = U := by
    rw [cb, Function.comp_assoc, range_comp, ← map_span, bu,
      map_comap_subtype, inf_eq_right.mpr huv]
  refine ⟨h₁, ?_⟩
  change U ⊔ span K (range ((c ∘ Sum.inl) ∘ Sum.inr)) = V
  rw [← h₁, ← span_union, ← Set.Sum.elim_range,
    show Sum.elim ((c ∘ Sum.inl) ∘ Sum.inl) ((c ∘ Sum.inl) ∘ Sum.inr) = c ∘ Sum.inl from
      funext (by rintro (_ | _) <;> rfl),
    cb, range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]

end OAI.NumberTheory.Transcendence
