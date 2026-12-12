module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.Geo.Resolution.Output
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Proof of resolution and SNC compactification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Limits

variable {U X B : Scheme.{0}} {f : X ⟶ Sp k} {g : U ⟶ X} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

private lemma in_smooth (f : X ⟶ Sp k) [Smooth f] [IsQuasiProjective f]
    (g : U ⟶ X) [IsImmersion g] (eq : g ≫ f = u) (snc : u.SNC D) :
    ∃ (M : Model u) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨_,i,a,_,_,rfl⟩ := (IsImmersion.isImmersion_iff_exists (f := g)).mp inferInstance
  obtain ⟨M,p,r,h,_⟩ := embedded f a i eq snc
  exact ⟨M,p,r,h⟩

private lemma using_ambient [IsImmersion g] (snc : (g ≫ f).SNC D)
    (b : B ⟶ Sp k) [Smooth b] [IsQuasiProjective b]
    (i : X ⟶ B) [IsClosedImmersion i] (e : i ≫ b = f) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨M,q,r,h⟩ := in_smooth b (g ≫ i) (by rw [Category.assoc, e]) snc
  have := Smooth.isReduced M.π
  have : IsDominant M.j := ⟨M.dense⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant M.j
  have le : i.ker ≤ q.ker := by
    have eq : (g ≫ i).ker = q.ker := by
      rw [← r.comm, Hom.ker_comp, M.j.ker_eq_bot, IdealSheafData.map_bot]
    rw [← eq, Hom.ker_comp, ← IdealSheafData.map_bot]
    exact map_mono i bot_le
  let p := IsClosedImmersion.lift i q le
  have fac : p ≫ i = q := IsClosedImmersion.lift_fac ..
  have := IsProjective.of_isClosedImmersion i
  have : IsProjective p := by rw [← IsProjective.comp_iff p i, fac]; exact r.projective
  refine ⟨M,p,M.resolves_of ?_ ?_ ?_,h⟩
  · exact (congrArg (p ≫ ·) e.symm).trans (by rw [← Category.assoc, fac, r.over])
  · rw [← cancel_mono i, Category.assoc, fac, r.comm]
  · rw [← r.preimage, ← fac]
    rintro y ⟨x,hx⟩
    exact ⟨x,congrArg i hx⟩

open scoped AlgebraicGeometry

private lemma smooth_p (S : Scheme.{0}) (σ : Type) [Finite σ] :
    Smooth (prod.fst : S ⨯ PSpace σ ⟶ S) := by
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Hom.smoothAt _ _

attribute [local instance] smooth_p

theorem resolveExt_proof [IsImmersion g] [IsQuasiProjective f] (snc : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D := by
  obtain ⟨σ,_,l,hl⟩ := IsQuasiProjective.embedding (f := f)
  obtain ⟨B,i,a,_,_,eq⟩ := IsImmersion.isImmersion_iff_exists.mp hl
  have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : Sp k ⨯ PSpace σ ⟶ Sp k)
  have := IsQuasiProjective.of_isImmersion a
  exact using_ambient snc (a ≫ prod.fst) i (by rw [← Category.assoc, eq, prod.lift_fst])

theorem compactifyExt_proof [IsQuasiProjective u] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D := by
  obtain ⟨_,_,l,_⟩ := IsQuasiProjective.embedding (f := u)
  obtain ⟨M,_,r,h⟩ := in_smooth prod.fst (prod.lift u l) (prod.lift_fst ..) snc
  exact ⟨M,r.projective_comp inferInstance,h⟩

open LineBundle

omit [CharZero k] in
private lemma hyperplane (M : Model u) [IsProjective M.π]
    (ha : M.Y.AmpleUnit (Set.range M.j)) : M.Hyperplane := by
  obtain ⟨L,t,hL,ht,hu⟩ := ha
  obtain ⟨d,hd,v⟩ := hL.exists_isVeryAmple M.π
  obtain ⟨σ,_,s,h,_⟩ := isVeryAmple_iff.mp v
  let s' : Option σ → M.Y.Raw
    | none => t ^ d
    | some i => s i
  have g : (L ^ d).Generates s' := by
    constructor
    · rintro (_|i)
      · exact ht.pow d
      · exact h.reg i
    · intro y
      obtain ⟨i,hi⟩ := h.exists_isUnit y
      exact ⟨some i,hi⟩
  refine ⟨_,inferInstance,g.hom,none,?_,fun y => (g.hasCoords.mem_chart _ y).trans
    ((isUnit_pow_iff hd.ne').trans (hu y))⟩
  have := IsProjective.isProper M.π
  rw [IsClosedImmersion.iff_isProper_and_mono, ← IsProper.comp_iff (g := prod.fst),
    prod.lift_fst]
  refine ⟨inferInstance,⟨?_⟩⟩
  intro Z a b e
  have e' := congrArg (· ≫ prod.snd) e
  have e'' := congrArg (· ≫ prod.fst) e
  simp only [Category.assoc, prod.lift_snd, prod.lift_fst] at e' e''
  rw [← cancel_mono (prod.lift M.π h.hom)]
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst]
  · simp only [Category.assoc, prod.lift_snd]
    rw [(h.hasCoords.comp a).eq_iff_cross (h.hasCoords.comp b)]
    rw [(g.hasCoords.comp a).eq_iff_cross (g.hasCoords.comp b)] at e'
    exact fun i j => e' (some i) (some j)

private lemma ample_chart {σ : Type} [Finite σ] (S : Scheme.{0}) [IsAffine S] (i : σ) :
    AmpleUnit (Set.range (PSpace.ofAffine S i)) := by
  refine ⟨_,_,?_,PSpace.reg_relX S i,fun x => ?_⟩
  · have : IsAffineHom (prod.snd : S ⨯ PSpace σ ⟶ _) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasBinaryProduct' _ _) inferInstance
    exact (PSpace.isAmple_O1 σ).pull_affine prod.snd
  · rw [PSpace.isUnit_relX, ← PSpace.opensRange_ofAffine]
    rfl

theorem compactifyAffineExt_proof [IsAffine U] (snc : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D := by
  classical
  have := snc.smooth
  obtain ⟨σ,_,l,hl,_⟩ := exists_isClosedImmersion_affineSpace u
  -- As for quasi-projectivity of affine space.
  let i : Option σ := none
  let e : { j // j ≠ i } ≃ σ := (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e (Sp k)) := by
    refine ⟨AffineSpace.reindex e.symm _, ?_, ?_⟩
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e.symm)) (TypeCat.ofHom (⇑e)) (Sp k)).symm.trans
        ((congrArg (fun f : σ → σ => AffineSpace.reindex f (Sp k))
          (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id (Sp k)))
    · exact (AffineSpace.reindex_comp (TypeCat.ofHom (⇑e)) (TypeCat.ofHom (⇑e.symm)) (Sp k)).symm.trans
        ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f (Sp k))
          (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id (Sp k)))
  obtain ⟨M,_,r,h,ha⟩ := embedded prod.fst (PSpace.ofAffine (Sp k) i)
      (l ≫ AffineSpace.reindex e (Sp k)) (by simp [hl]) snc
  have hp := r.projective_comp inferInstance
  exact ⟨M,hp,hyperplane M (ha (ample_chart (Sp k) i)),h⟩

omit [CharZero k] in
private lemma empty_snc (h : Smooth u) : u.SNC Empty.elim :=
  Hom.snc_empty.mpr h

/-- Resolution in characteristic zero and SNC compactification.
See `Spec.lean` for the statements. -/
theorem assemblyStep : Resolution where
  resolve _ _ _ _ h := by
    obtain ⟨M,p,r,_⟩ := resolveExt_proof (empty_snc h)
    exact ⟨M,p,r⟩
  compactify _ _ h := by
    obtain ⟨M,hp,_⟩ := compactifyExt_proof (empty_snc h)
    exact ⟨M,hp⟩
  compactifyAffine _ _ h := by
    obtain ⟨M,hp,ha,_⟩ := compactifyAffineExt_proof (empty_snc h)
    exact ⟨M,hp,ha⟩
  resolveExt _ _ _ _ _ _ := resolveExt_proof
  compactifyExt _ _ _ _ := compactifyExt_proof
  compactifyAffineExt _ _ _ _ := compactifyAffineExt_proof

end OAI.NumberTheory.Transcendence.Resolution
