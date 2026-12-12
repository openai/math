module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Affine.Union
import Mathlib.Analysis.Complex.Tietze

/-! # Affine replacement

There is an affine scheme mapping into any separated finite type scheme
over an affine noetherian base, with continuous sections on normal analytic fibers.

This will let us restrict to affines in a Nori naturality argument,
even on potentially singular and non-quasi-projective schemes.
-/

open CategoryTheory Topology

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X A : SFT S}

private def LiftsOver (f : A ⟶ X) (U : X.X.Opens) : Prop :=
  ∀ (s : S.pt ℂ) (T : Type) [TopologicalSpace T] [NormalSpace T]
    (x : C(T, X.pt s)), (∀ t, (x t).val.support ∈ U) →
    ∃ y : C(T, A.pt s), ∀ t, f.pt (y t) = x t

private def CanLift (X : SFT S) (U : X.X.Opens) : Prop :=
  ∃ (A : SFT S) (f : A ⟶ X), IsAffine A.X ∧ LiftsOver f U

private lemma canLift_affine [IsLocallyNoetherian S] {U : X.X.Opens}
    (h : IsAffineOpen U) : CanLift X U := by
  refine ⟨_, X.openImm U, h, ?_⟩
  intro s T _ _ x hx
  have H (t : T) : x t ∈ Set.range (X.openImm U).pt := by
    rw [Hom.mem_range_analytic_pt, openImm_hom, U.range_ι]
    exact hx t
  choose y hy using H
  refine ⟨⟨y, ((X.openImm U).isEmbedding_pt s).continuous_iff.mpr ?_⟩, hy⟩
  exact x.continuous.congr (fun t => (hy t).symm)

private lemma refine_cover {T : Type} [TopologicalSpace T] [NormalSpace T]
    {s : S.pt ℂ} (x : C(T, X.pt s)) (U V : X.X.Opens)
    (h : ∀ t, (x t).val.support ∈ U ⊔ V) :
    ∃ R R' : Set T, IsClosed R ∧ IsClosed R' ∧ (∀ t, t ∈ R ∨ t ∈ R') ∧
      (∀ t ∈ R, (x t).val.support ∈ U) ∧ (∀ t ∈ R', (x t).val.support ∈ V) := by
  let p := fun t => (x t).val.support
  have pc : Continuous p :=
    Scheme.pt.continuous_support.comp (continuous_subtype_val.comp x.continuous)
  obtain ⟨L, hL, hL₁, hL₂⟩ := normal_exists_closure_subset
    (V.isOpen.preimage pc).isClosed_compl (U.isOpen.preimage pc)
    (fun t ht => Or.resolve_right (h t) ht)
  refine ⟨closure L, Lᶜ, isClosed_closure, hL.isClosed_compl, fun t => ?_,
    fun _ ht => hL₂ ht, fun t ht => ?_⟩
  · exact (em (t ∈ L)).imp_left (fun h => subset_closure h)
  · exact not_not.mp (fun hn => ht (hL₁ (a := t) hn))

/-- Extend the coordinates of a lift globally. -/
private lemma LiftsOver.extend {P : SFT S} {f : A ⟶ X} {U : X.X.Opens}
    (hf : LiftsOver f U) (i : A ⟶ P)
    {s : S.pt ℂ} [TietzeExtension.{0} (P.pt s)]
    {T : Type} [TopologicalSpace T] [NormalSpace T]
    (x : C(T, X.pt s)) {R : Set T} (hc : IsClosed R)
    (h : ∀ t ∈ R, (x t).val.support ∈ U) :
    ∃ p : C(T, P.pt s), ∀ t ∈ R, ∃ a, f.pt a = x t ∧ i.pt a = p t := by
  have : NormalSpace R := hc.isClosedEmbedding_subtypeVal.normalSpace
  obtain ⟨a, ha⟩ := hf s R (x.restrict R) (fun t => h t t.property)
  obtain ⟨p, hp⟩ := ContinuousMap.exists_restrict_eq hc
    ⟨i.pt ∘ a, (i.continuous_pt s).comp a.continuous⟩
  refine ⟨p, fun t ht => ⟨a ⟨t, ht⟩, ha _, ?_⟩⟩
  exact DFunLike.congr_fun hp.symm ⟨t, ht⟩

private lemma tte (n : Type) [Finite n] (s : S.pt ℂ) :
    TietzeExtension.{0} ((affSpace n S).pt s) :=
  .of_homeo (affSpacePtHomeo n s)

variable [IsAffine S]

private lemma canLift_sup {U V : X.X.Opens}
    (hU : CanLift X U) (hV : CanLift X V) : CanLift X (U ⊔ V) := by
  obtain ⟨A, f, _, hf⟩ := hU
  obtain ⟨B, g, _, hg⟩ := hV
  obtain ⟨n, _, i, _⟩ := A.exists_closedImmersion_affSpace
  obtain ⟨m, _, j, _⟩ := B.exists_closedImmersion_affSpace
  obtain ⟨W, k, a, b, hW, _, ha, hb⟩ := exists_affine_merge f g i j
  refine ⟨W, k ≫ fst _ _, hW, ?_⟩
  intro s T _ _ x hx
  obtain ⟨R, R', hc, hc', cov, h, h'⟩ := refine_cover x U V hx
  have := tte n s
  have := tte m s
  obtain ⟨p, hp⟩ := hf.extend i x hc h
  obtain ⟨q, hq⟩ := hg.extend j x hc' h'
  have hl (t : T) : pairPt (x t) (pairPt (p t) (q t)) ∈ Set.range k.pt := by
    rcases cov t with ht|ht
    · obtain ⟨z, hz₁, hz₂⟩ := hp t ht
      refine ⟨a.pt (pairPt z (q t)), ?_⟩
      rw [← pt_comp, ha]
      simp [hz₁, hz₂]
    · obtain ⟨z, hz₁, hz₂⟩ := hq t ht
      refine ⟨b.pt (pairPt (p t) z), ?_⟩
      rw [← pt_comp, hb]
      simp [hz₁, hz₂]
  choose y hy using hl
  have cy : Continuous y := by
    apply (k.isEmbedding_pt s).continuous_iff.mpr
    exact (continuous_pairPt x.continuous (continuous_pairPt p.continuous q.continuous)).congr
      (fun t => (hy t).symm)
  refine ⟨⟨y, cy⟩, fun t => ?_⟩
  change (k ≫ _).pt (y t) = _
  rw [pt_comp, hy, fst_pairPt]

private lemma canLift_top [IsLocallyNoetherian S] : CanLift X ⊤ :=
  compact_open_induction_on (P := CanLift X) ⊤ isCompact_univ
    (canLift_affine (isAffineOpen_bot _))
    (fun _ _ U h => canLift_sup h (canLift_affine U.property))

/-- There is an affine scheme over `X` with continuous sections on
(normal) analytic fibers. -/
public lemma exists_affine_replacement (X : SFT S) [IsLocallyNoetherian S] :
    ∃ (A : SFT S) (f : A ⟶ X), IsAffine A.X ∧
      ∀ s : S.pt ℂ, NormalSpace (X.pt s) →
        ∃ σ : C(X.pt s, A.pt s), ∀ x, f.pt (σ x) = x := by
  obtain ⟨A, f, ha, hf⟩ := canLift_top (X := X)
  refine ⟨A, f, ha, ?_⟩
  intro s hs
  exact hf s (X.pt s) (.id _) (fun _ => trivial)

end AlgebraicGeometry.SFT
