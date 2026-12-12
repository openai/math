module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Vojta.Noetherian

/-!
# A uniform slope on the whole geometric open

Follows [L], “The maximal open”, using just the `QEff` slope consequence.
Work over a field satisfying `DenseOpen.DenseOpenStatement`
(available for algebraically closed fields of characteristic zero).

1. Extend the dense-open theorem to singular targets by resolving and
   using resolution invariance of the section test.
2. By dévissage through the closed subvarieties, a bound holds off
   some closed subset of the bad union.
3. Each non-log-general closed subvariety (not contained in D) must lie in
   the exception for any bound with ample H and positive n. Thus the bad
   union itself is closed; also, proper in the
   log-general case by applying step 1 at the top level.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Exceptional

attribute [local instance low] IsProjective.isProper IsProjective.of_isClosedImmersion

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- The bound with coefficient n for all tests centered (generically) at x. -/
@[expose] def Bound (π : X ⟶ Sp k) (D : Set X) (H : X.Line) (x : X) (n : ℕ) : Prop :=
  ∀ {Y : Scheme} (f : Y ⟶ X) [IsProjective (f ≫ π)] [IsIntegral Y] [Nontrivial Y],
    SNC (f ≫ π) (f ⁻¹' D) → Big (f.lineMap H) → f (genericPoint Y) = x →
      QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H)

variable {π : X ⟶ Sp k} {D : Set X} {H : X.Line}

lemma Bound.mono {x : X} {n m : ℕ} (h : Bound π D H x n) (hn : 0 < n) (hle : n ≤ m) :
    Bound π D H x m := by
  intro Y f _ _ _ hs hb he
  have h' := h f hs hb he
  have hk := h'.mul hb.qEff
  rw [div_mul_cancel] at hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_div_right_comm]
  exact h'.mul ((hk.of_pow hn).pow _)

lemma Bound.of_closed (i : Y ⟶ X) [IsClosedImmersion i] {y : Y} {n : ℕ}
    (h : Bound (i ≫ π) (i ⁻¹' D) (i.lineMap H) y n) :
    Bound π D H (i y) n := by
  intro Z f hp _ _ hs hb he
  obtain ⟨g, rfl⟩ := IsClosedImmersion.exists_lift_of_reduced f i (by
    rintro _ ⟨z, rfl⟩
    exact ((genericPoint_specializes z).map f.continuous).mem_closed
      i.isClosedEmbedding.isClosed_range ⟨y, he.symm⟩)
  rw [Category.assoc] at hp hs ⊢
  rw [Scheme.Hom.comp_lineMap] at hb ⊢
  exact h g hs hb (i.isClosedEmbedding.injective he)

lemma denseOpen (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenStatement k)
    [CharZero k] [IsSeparated π]
    (hl : LogGeneral π D) (H : X.Line) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ ∃ n : ℕ, 0 < n ∧ ∀ x ∈ U, Bound π D H x n := by
  obtain ⟨V, a, ha, hk⟩ := hl
  have := ha.integral
  have := ha.projective
  have := ha.proper
  obtain ⟨W, ho, hne, n, hn, good⟩ := lcd _ _ ha.snc hk (a.lineMap H)
  obtain ⟨U, hd, hiso, hU⟩ := ha.birat.exists_dense_open_preimage_subset
    (U := ⟨W, ho⟩) (ho.dense hne)
  refine ⟨U, hd, n, hn, ?_⟩
  rintro x hx Y f hp _ _ hs hb rfl
  obtain ⟨Z, b, g, hr, e⟩ := exists_resolves_lift a f (f ≫ π) hs.isClosed
    (Set.nonempty_compl.mp hs.dense_compl.nonempty) ⟨_, hiso hx⟩
  have := hr.integral
  have := hr.proper
  have := hr.birat.surjective
  have := b.surjective.nontrivial
  have := isNoetherian_of_finiteType (f ≫ π)
  have := hs.smooth
  have ep : g ≫ a ≫ π = b ≫ f ≫ π := by rw [← Category.assoc, e, Category.assoc]
  have el : g.lineMap (a.lineMap H) = b.lineMap (f.lineMap H) := by
    simpa only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] using
      congrArg (fun i ↦ i.lineMap H) e
  have ed : g ⁻¹' (a ⁻¹' D) = b ⁻¹' (f ⁻¹' D) := by
    change (g ≫ a) ⁻¹' D = (b ≫ f) ⁻¹' D
    rw [e]
  have : IsProjective (g ≫ a ≫ π) := ep.symm ▸ hr.projective
  apply (canon.qEff_resolves_iff hs.nc hr n (f.lineMap H)).mp
  rw [← ep, ← el, ← ed]
  apply good g
  · rw [ep, ed]; exact hr.snc
  · rw [el]; exact hb.pull_birat hr.birat
  · obtain ⟨z, hz⟩ := b.surjective (genericPoint Y)
    refine ⟨z, hU (x := g z) ?_⟩
    change (g ≫ a) z ∈ U
    rwa [e, Scheme.Hom.comp_apply, hz]

lemma logGeneral_of_subsingleton [CharZero k] [IsProper π] [IsIntegral X] [Subsingleton X]
    (hD : IsClosed D) (hD' : D ≠ Set.univ) : LogGeneral π D := by
  obtain ⟨V, f, hf⟩ := exists_resolves π hD hD'
  have := hf.integral
  have := hf.proper
  have : IsIso f := isIso_of_range_subset_isoLocus .of_id_fst (by
    intro x _
    exact (Subsingleton.elim (genericPoint X) x) ▸ hf.birat.genericPoint_mem_isoLocus)
  have : Subsingleton V := f.isOpenEmbedding.injective.subsingleton
  exact ⟨V, f, hf, big_of_subsingleton _⟩

lemma subset_badUnion [CharZero k] [IsProper π]
    (hD : IsClosed D) [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hn : ¬ LogGeneral (i ≫ π) (i ⁻¹' D)) : Set.range i ⊆ badUnion π D := by
  by_cases hd : i ⁻¹' D = Set.univ
  · rintro _ ⟨y, rfl⟩
    exact .inl (show y ∈ i ⁻¹' D by rw [hd]; trivial)
  have : Nontrivial Y := by
    by_contra! h
    exact hn (logGeneral_of_subsingleton (hD.preimage i.continuous) hd)
  exact fun x hx ↦ .inr ⟨Y, inferInstance, this, i, inferInstance, hd, hn, hx⟩

variable [CharZero k] [IsProper π]

lemma badUnion_subset_of_bound (hD : IsClosed D)
    (hH : H.IsAmple) {E : Set X} (hE : IsClosed E)
    {n : ℕ} (hn : 0 < n) (b : ∀ x, x ∉ E → Bound π D H x n) :
    badUnion π D ⊆ D ∪ E := by
  rintro x (hx | ⟨Y, _, _, i, _, hd, hl, y, rfl⟩)
  · exact .inl hx
  right
  by_contra he
  obtain ⟨V, a, ha⟩ := exists_resolves (i ≫ π) (hD.preimage i.continuous) hd
  apply hl
  refine ⟨_, _, ha, ?_⟩
  have := ha.integral
  have := ha.proper
  have := ha.birat.surjective
  have := a.surjective.nontrivial
  have := isNoetherian_of_finiteType (i ≫ π)
  have := isNoetherian_of_finiteType a
  have hb : Big ((a ≫ i).lineMap H) := by
    rw [Scheme.Hom.comp_lineMap]
    exact (hH.pull_affine i).big.pull_birat ha.birat
  have : IsProjective ((a ≫ i) ≫ π) := (Category.assoc a i π).symm ▸ ha.projective
  rw [← Category.assoc]
  apply (big_iff_exists_qEff_div hb).mpr
  refine ⟨n, hn, b _ ?_ (a ≫ i) (by rw [Category.assoc]; exact ha.snc) hb rfl⟩
  obtain ⟨v, rfl⟩ := a.surjective y
  exact fun h ↦ he (((genericPoint_specializes v).map (a ≫ i).continuous).mem_closed hE h)

variable (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenStatement k)
include canon lcd

lemma maximal (hD : IsClosed D) (hH : H.IsAmple) :
    IsClosed (badUnion π D) ∧
    ∃ n : ℕ, 0 < n ∧ ∀ x, x ∉ badUnion π D → Bound π D H x n := by
  have := isNoetherian_of_finiteType π
  obtain ⟨E, he, hle, n, b⟩ := globalize (badUnion π D)
    (fun x m ↦ Bound π D H x (m+1))
    (fun _ _ _ h b ↦ b.mono (Nat.succ_pos _) (Nat.succ_le_succ h)) (by
      intro Y _ i _ hn
      have hl : LogGeneral (i ≫ π) (i ⁻¹' D) := by
        by_contra h
        exact hn (Set.preimage_eq_univ_iff.mpr (subset_badUnion hD i h))
      obtain ⟨U, hd, _|n, hn', hU⟩ := denseOpen canon lcd hl (i.lineMap H)
      · simp at hn'
      refine ⟨_, U.isOpen.isClosed_compl, ?_, n,
        fun y hy ↦ Bound.of_closed i (hU y (not_not.mp hy))⟩
      exact Set.nonempty_compl.mp (by rw [compl_compl]; exact hd.nonempty))
  have eq : badUnion π D = D ∪ E :=
    (badUnion_subset_of_bound hD hH he (Nat.succ_pos _) b).antisymm
      (Set.union_subset Set.subset_union_left hle)
  exact ⟨eq.symm ▸ hD.union he, n+1, Nat.succ_pos _, fun x h ↦ b x (fun he ↦ h (hle he))⟩

omit [IsProper π] in
lemma badUnion_closed [IsProjective π] (hD : IsClosed D) : IsClosed (badUnion π D) :=
  have ⟨_, hH⟩ := IsProjective.exists_isAmple π
  (maximal canon lcd hD hH).1

omit [IsProper π] in
lemma badUnion_ne_univ [IsProjective π] (hD : IsClosed D) (hD' : D ≠ Set.univ)
    (hl : LogGeneral π D) : badUnion π D ≠ Set.univ := by
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  obtain ⟨U, hd, n, hn, b⟩ := denseOpen canon lcd hl H
  obtain ⟨x, hxD, hx⟩ := hd.inter_open_nonempty _ hD.isOpen_compl (Set.nonempty_compl.mpr hD')
  intro h
  rcases badUnion_subset_of_bound hD hH U.isOpen.isClosed_compl hn
    (fun x hx ↦ b x (not_not.mp hx)) (h.symm ▸ Set.mem_univ x) with hx'|hx'
  · exact hxD hx'
  · exact hx' hx

end OAI.NumberTheory.Vojta.Geometry.Exceptional
