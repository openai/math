module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Field extension lemmas on differentials

Some supplements to the characteristic-zero field theory API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h

variable {k}

variable {ι : Type*}

lemma li_dlog_iff [CharZero K] {x : ι → K} :
    LinearIndependent K (dlog k ∘ x) ↔ AlgebraicIndependent k x := by
  constructor
  · intro h
    have hne (i) : x i ≠ 0 := by
      intro hn
      exact h.ne_zero i (by simp [hn])
    rw [ai_iff_li_differential]
    let u := fun i => Units.mk0 _ (hne i)
    have he : (D k K) ∘ x = u • (dlog k ∘ x) :=
      funext fun _ => (self_smul_dlog _ _).symm
    rw [he]
    exact h.units_smul u
  · intro h
    exact (ai_iff_li_differential.mp h).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (h.ne_zero i)))

variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]

lemma exists_extend_dual (f : Ω[K⁄k] →ₗ[K] L) :
    ∃ g : Ω[L⁄k] →ₗ[L] L, ∀ w, g (KaehlerDifferential.map k k K L w) = f w := by
  obtain ⟨d, hd⟩ := extend_derivation (E := L) (f.compDer (D k K))
  refine ⟨d.liftKaehlerDifferential, fun w => ?_⟩
  have htop : w ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    trivial
  induction htop using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, rfl⟩ := hw
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hd x
  | zero => simp
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul, LinearMap.map_smul_of_tower]

lemma li_map_iff {x : ι → Ω[K⁄k]} :
    LinearIndependent L (KaehlerDifferential.map k k K L ∘ x) ↔ LinearIndependent K x := by
  constructor
  · intro h
    refine LinearIndependent.of_comp (KaehlerDifferential.map k k K L) (h.restrict_scalars ?_)
    simpa [Algebra.smul_def] using (algebraMap K L).injective
  · intro h
    rw [li_iff_dual]
    intro y
    obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap h y
    obtain ⟨g, hg⟩ := exists_extend_dual L f
    exact ⟨g, fun i => (hg _).trans (hf i)⟩

-- Adapted from `Transcendence.Fields.ker_dProj` for algebraMap
omit [CharZero L] in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x

lemma dlog_mem_span_iff {x : L} :
    dlog k x ∈ Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) ↔
    IsAlgebraic K x := by
  change _ ∈ Submodule.span _ (Set.range (dlog k ∘ (algebraMap K L))) ↔ _
  rw [Set.range_comp, span_dlog_eq, dlog_mem_dSpan_iff, ← ker_relative, LinearMap.mem_ker, map_D]
  exact OAI.NumberTheory.Transcendence.Fields.D_eq_zero

variable (k K)

lemma span_dlog_of_algebraic [Algebra.IsAlgebraic K L] :
    Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) = ⊤ := by
  apply top_unique
  rw [← span_dlog, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (dlog_mem_span_iff L).mpr (Algebra.IsAlgebraic.isAlgebraic _)

end OAI.NumberTheory.Vojta.Geometry
