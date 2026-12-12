module

public import OAI.NumberTheory.Vojta.Geometry.Lang.CurveDegree
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Vojta.Noetherian

/-!
# One closed point

* Uniform bound on geometric degree from slope. The pullback is ample
  as nonconstant maps are finite. We don't use a genus formula: the
  pulled-back boundaries range over finitely many possibilities.
* A high-degree closed point evaluates outside E.
* Evaluation there separates these maps; same argument, with E replaced
  by the diagonal in the square.
-/

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.Lang

attribute [local instance low] IsProjective.isProper

variable {k : Type} [Field k] [CharZero k] {C Z : Scheme.{0}}
variable (c : C ⟶ Sp k) [GeometricallyIntegral c]
  [IsProjective c] [SmoothOfRelativeDimension 1 c]
variable (p : Z ⟶ Sp k) [IsProjective p]

private lemma degree_bound {B : Set Z} (hB : IsClosed B)
    (props : ExceptionalProperties p B)
    {S : Set C} (hS : S.Finite) {H : Z.Line} (hH : H.IsAmple) :
    ∃ d : ℤ, ∀ f : C ⟶ Z, f ≫ p = c → (∃ x y, f x ≠ f y) → f ⁻¹' B ⊆ S →
      f ⁻¹' exceptional p B ≠ Set.univ → geomDegree c (f.lineMap H) ≤ d := by
  obtain ⟨n, -, slope⟩ := props.slope hH
  obtain ⟨d, hd⟩ := (hS.powerset.image fun D =>
      geomDegree c (logCanonical c D ^ n)).bddAbove
  refine ⟨d, ?_⟩
  rintro f rfl nc hD e
  have := GeometricallyIntegral.isIntegral_of_subsingleton (f ≫ p)
  have := IsProper.of_comp f p
  have := curve_finMap (f ≫ p) f nc
  have := curve_nontrivial (f ≫ p)
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  have snc := curve_snc (f ≫ p) (hB.preimage f.continuous) (fun h =>
    e (Set.eq_univ_of_forall fun x => props.subset (h.ge (Set.mem_univ x))))
  exact (geomDegree_mono _ (slope f snc (hH.pull_affine f).big e)).trans
    (hd ⟨_, hD, rfl⟩)

open Filter in
private lemma cut [AlgebraicGeometry.IsNoetherian Z] {H : Z.Line} (h : H.IsAmple)
    (V : Z.Opens) :
    ∃ n : ℕ, ∀ x ∈ V, ∃ s, (H ^ n).Reg s ∧ x ∈ Z.unitOpen s ∧ Z.unitOpen s ≤ V := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ x : {x : Z // x ∈ V}, ∃ s,
      (H ^ n).Reg s ∧ x.val ∈ Z.unitOpen s ∧ Z.unitOpen s ≤ V from
    let ⟨n, hn⟩ := this.exists
    ⟨n, fun x hx => hn ⟨x, hx⟩⟩
  have : CompactSpace {x : Z // x ∈ V} := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (V : Set Z))
  apply LineBundle.compact_eventually
  intro x
  obtain ⟨U, hx, -, le, hU⟩ := h.exists_eventually_unitOpen 1 x.property
  refine ⟨_, (U.isOpen.preimage continuous_subtype_val).mem_nhds hx, ?_⟩
  filter_upwards [hU] with n hn y hy
  obtain ⟨s, hs, e⟩ := hn
  rw [mul_one] at hs
  exact ⟨s, hs, by rw [e]; exact hy, e.le.trans le⟩

/-- Bad closed condition avoided on a sufficiently high-degree point. -/
private lemma detect_maps [AlgebraicGeometry.IsNoetherian Z]
    {E : Set Z} (he : IsClosed E) {H : Z.Line} (hH : H.IsAmple) (d : ℤ) :
    ∃ N : ℕ, ∀ {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
      (t : Sp K ⟶ C) [Mono t] (_ : t ≫ c = Sp.map (algebraMap k K))
      (_ : N < Module.finrank k K) (f : C ⟶ Z) (_ : geomDegree c (f.lineMap H) ≤ d),
        f ⁻¹' E ≠ Set.univ → ∀ x, (t ≫ f) x ∉ E := by
  obtain ⟨n, hn⟩ := cut hH ⟨Eᶜ, he.isOpen_compl⟩
  refine ⟨(n * d).toNat, ?_⟩
  intro K _ _ _ t _ ht hN f bound ne x
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr ne
  obtain ⟨s, hs, hzs, le⟩ := hn (f z) hz
  have iff (y) : IsUnit (f.rawMap s y) ↔ f y ∈ Z.unitOpen s := by
    rw [f.isUnit_rawMap, hs.mem_unitOpen]
  refine le ((iff _).mp (detect c (hs.pull f) ⟨z, (iff z).mpr hzs⟩ t ht ?_ x))
  rw [map_pow, geomDegree_pow]
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n)).trans_lt (by omega)

private lemma diag_iff {Z T : Scheme.{0}} {R : Scheme.{0}} (p : Z ⟶ R) [IsSeparated p]
    (h : T ⟶ pullback p p) [AlgebraicGeometry.IsReduced T] :
    h ⁻¹' Set.range (pullback.diagonal p) = Set.univ ↔
      h ≫ pullback.fst p p = h ≫ pullback.snd p p := by
  rw [Set.preimage_eq_univ_iff]
  constructor
  · intro hg
    obtain ⟨_, rfl⟩ := IsClosedImmersion.exists_lift_of_reduced _ _ hg
    rw [Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  · intro eq
    have w : h = (h ≫ pullback.fst p p) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, eq]
    rw [w]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- A single high-degree closed point of C distinguishes all nonconstant
maps under consideration, and its evaluations avoid the exceptional set. -/
public lemma one_point {B : Set Z} (hB : IsClosed B)
    (props : ExceptionalProperties p B)
    {S : Set C} (hS : S.Finite)
    (P : Set (C ⟶ Z))
    (hP : ∀ f ∈ P, f ≫ p = c ∧ (∃ x y, f x ≠ f y) ∧
      f ⁻¹' B ⊆ S ∧ f ⁻¹' exceptional p B ≠ Set.univ) :
    ∃ N : ℕ, ∀ {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
      (t : Sp K ⟶ C) [Mono t] (_ : t ≫ c = Sp.map (algebraMap k K))
      (_ : N < Module.finrank k K),
      (∀ f ∈ P, ∀ x, (t ≫ f) x ∉ exceptional p B) ∧ Set.InjOn (t ≫ ·) P := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton c
  have := isNoetherian_of_finiteType p
  have := isNoetherian_of_finiteType (pullback.snd p p ≫ p)
  obtain ⟨H, hH⟩ := IsProjective.exists_isVeryAmple p
  obtain ⟨d, hd⟩ := degree_bound c p hB props hS hH.isAmple
  have bd (f) (hf : f ∈ P) : geomDegree c (f.lineMap H) ≤ d := by
    obtain ⟨e, nc, hs, ne⟩ := hP f hf
    exact hd f e nc hs ne
  have ample := ((hH.baseChange (IsPullback.of_hasPullback p p)).comp hH).isAmple
  obtain ⟨u, hu⟩ := detect_maps c props.closed hH.isAmple d
  obtain ⟨v, hv⟩ := detect_maps c (pullback.diagonal p).isClosedEmbedding.isClosed_range
    ample (d + d)
  refine ⟨max u v, ?_⟩
  intro K _ _ _ t _ ht hN
  obtain ⟨nu, nv⟩ := max_lt_iff.mp hN
  refine ⟨fun f hf => hu t ht nu f (bd f hf) (hP f hf).2.2.2, ?_⟩
  intro f hf g hg he
  obtain ⟨h, rfl, rfl⟩ := (IsPullback.of_hasPullback p p).exists_lift f g
    ((hP f hf).1.trans (hP g hg).1.symm)
  have hw := (diag_iff p (t ≫ h)).mpr (by rw [Category.assoc, Category.assoc]; exact he)
  rw [← diag_iff]
  by_contra ne
  let x : Sp K := Classical.ofNonempty
  refine hv t ht nv h ?_ ne x (hw.ge (Set.mem_univ x))
  rw [map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, geomDegree_mul]
  exact add_le_add (bd _ hf) (bd _ hg)

end OAI.NumberTheory.Vojta.Geometry.Lang
