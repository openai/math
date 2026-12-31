module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Convention
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.PerfectionFlat
import OAI.NumberTheory.Langlands.AG.CoreAffine
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The flat neighborhood

The trait point is flat over the parameter line, and on overlaps
ring maps agree modulo all powers of the parameter.
-/

public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

namespace TraitPoint.Admissible
variable {b : TraitPoint S} (hb : b.Admissible) {A : R.Alg} {f g : b.B ⟶ A}

include hb
lemma overlap (e : R.line.map f b.t = R.line.map g b.t) (x : b.B) (n : ℕ) :
    (f.hom b.π) ^ n ∣ f.hom x - g.hom x := by
  have := hb.perfect
  let π := core.proj R.p b.B
  let lift (f : b.B ⟶ A) : b.B ⟶ core R.p A := inv π ≫ core.map R.p f
  have proj (f) : lift f ≫ core.proj R.p A = f := by
    rw [show lift f = _ from rfl,Category.assoc,core.map_proj]
    exact IsIso.inv_hom_id_assoc _ _
  have lt (f) : (lift f).hom b.π = R.line.map f b.t :=
    congrArg (fun h => h.hom b.t) (IsIso.hom_inv_id_assoc π (core.map R.p f))
  have gle {x} (eq : (lift f).hom x = (lift g).hom x) : f.hom x = g.hom x := by
    rw [← proj f, ← proj g]
    exact congrArg _ eq
  have eπ := (lt f).trans (e.trans (lt g).symm)
  obtain ⟨y,m,P,dvd,hpow⟩ := hb.density x n
  have ey : f.hom y = g.hom y := by
    apply gle
    cases subsingleton_or_nontrivial ↑(core R.p A)
    · exact Subsingleton.elim ..
    have := ZeroCast.charP (core R.p A) R.p
    apply (iterateFrobeniusEquiv _ R.p m).injective
    rw [iterateFrobeniusEquiv_apply,iterateFrobenius_def,
      iterateFrobeniusEquiv_apply,iterateFrobenius_def]
    rw [← map_pow,← map_pow,hpow,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,eπ]
  have hf := map_dvd f.hom dvd
  have hg := map_dvd g.hom dvd
  rw [map_pow,map_sub,ey] at hf
  rw [map_pow,map_sub,← gle eπ] at hg
  simpa using dvd_sub hf hg

lemma unique_origin (hf : R.line.map f b.t = (0 : R.Coord A))
    (hg : R.line.map g b.t = (0 : R.Coord A)) : f = g := by
  have e :
      f.hom b.π = (core.proj R.p A).hom (R.line.map f b.t) :=
    congrArg (fun h => h.hom b.t) (core.map_proj R.p f).symm
  apply CommAlgCat.hom_ext; ext x
  have h := hb.overlap (hf.trans hg.symm) x 1
  rw [pow_one,e,hf,map_zero,zero_dvd_iff,sub_eq_zero] at h
  exact h

open Polynomial

private lemma small_image (K : Type) [CommRing K] [IsDomain K] [Algebra R.k K]
    (f : b.B →ₐ[R.k] K) (e : f b.π = 0) (x : b.B) :
    ∃ z : R.k, algebraMap _ _ z = f x := by
  obtain ⟨y,m,P,dvd,hpow⟩ := hb.density x 1
  have h := map_dvd f dvd
  rw [pow_one,e,map_sub,zero_dvd_iff,sub_eq_zero] at h
  obtain ⟨z,hz⟩ := (iterateFrobeniusEquiv R.k R.p m).surjective (P.eval 0)
  have := charP_of_injective_algebraMap (algebraMap R.k K).injective R.p
  refine ⟨z,(frobenius_inj K R.p).iterate m ?_⟩
  rw [iterateFrobeniusEquiv_apply,iterateFrobenius_def] at hz
  rw [h,iterate_frobenius,iterate_frobenius,← map_pow,← map_pow,hpow,
    ← aeval_algHom_apply,e,hz]
  rw [aeval_def,← eval₂_at_apply,map_zero]

private lemma residue : ∃ f : b.B →ₐ[R.k] R.k, f b.π = 0 := by
  obtain ⟨m,hm,e⟩ := Ideal.exists_le_maximal (Ideal.span {b.π})
    (by rw [Ne,Ideal.span_singleton_eq_top]; exact hb.nonunit)
  let f := Ideal.Quotient.mkₐ R.k m
  have z : f b.π = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (e (Ideal.subset_span rfl))
  let g := Algebra.ofId R.k (b.B ⧸ m)
  have s : Function.Surjective g := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hb.small_image _ f z y
  let j := (AlgEquiv.ofBijective g ⟨g.injective,s⟩).symm.toAlgHom
  exact ⟨j.comp f, by rw [AlgHom.comp_apply,z,map_zero]⟩

lemma origin (A : R.Alg) : ∃ f : b.B ⟶ A, R.line.map f b.t = (0 : R.Coord A) := by
  obtain ⟨f,hf⟩ := hb.residue
  let g : b.B ⟶ baseAlg R.k := CommAlgCat.ofHom f
  have hg : R.line.map g b.t = (0 : R.Coord _) := by
    apply (ConcreteCategory.isIso_iff_bijective (core.proj R.p _)).mp (by infer_instance) |>.injective
    rw [map_zero]
    exact (congrArg (fun h => h.hom b.t) (core.map_proj R.p g)).trans hf
  refine ⟨g ≫ fromBase A,?_⟩
  erw [R.line.map_comp,hg]
  exact map_zero (core.map R.p (fromBase A)).hom

private lemma elementaryFlat :
    RingHom.Flat (aeval b.π : R.k[X] →ₐ[R.k] b.B).toRingHom := by
  have := hb.domain
  have ht : Transcendental R.k b.π := fun h =>
    hb.nonunit (h.isIntegral.isUnit hb.nonzero)
  let := (aeval b.π : R.k[X] →ₐ[R.k] b.B).toRingHom.toAlgebra
  have h : Function.Injective (algebraMap R.k[X] b.B) := transcendental_iff_injective.mp ht
  change Module.Flat R.k[X] b.B
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr h

set_option backward.isDefEq.respectTransparency.types false in
lemma flat : Flat (ofPoint b.t : Spec b.B ⟶ R.line) := by
  have := hb.perfect
  have : IsPerfect R.p (Spec b.B) := (isPerfect_spec ..).mpr this
  let P : R.Alg := CommAlgCat.of _ R.k[X]
  -- Present the parameter line; cf. Ground.Drain
  let j : R.line ⟶ (Spec P).onCore R.p :=
    { app := fun {A} t => CommAlgCat.ofHom (aeval (t : R.Coord A))
      naturality := by
        intro A B f t
        apply CommAlgCat.hom_ext
        apply Polynomial.algHom_ext
        change aeval (R := R.k) (A := R.Coord B) (R.line.map f t) X =
          (core.map R.p f).hom (aeval (R := R.k) (A := R.Coord A) t X)
        rw [aeval_X,aeval_X]
        rfl }
  have : IsIso j := (Space.isIso_iff_bijective _).mpr fun A => by
    refine ⟨?_,fun g => ⟨(show P ⟶ core R.p A from g) X,?_⟩⟩
    · intro x y e
      have h := congrArg (fun z : P ⟶ core R.p A => z X) e
      change aeval (R := R.k) (A := R.Coord A) x X = aeval (R := R.k) (A := R.Coord A) y X at h
      rwa [aeval_X,aeval_X] at h
    · exact CommAlgCat.hom_ext (Polynomial.algHom_ext (aeval_X (R := R.k) (A := R.Coord A) _))
  let i := j ≫ corePerfection R.p _
  have : IsIso i := by
    have := (IsAffine.spec P).isIso_corePerfection R.p
    exact IsIso.comp_isIso
  let p := perfection.proj R.p (Spec b.B)
  have : IsIso p := by unfold p; infer_instance
  let f := Spec.map (show P ⟶ b.B from CommAlgCat.ofHom (aeval b.π))
  have e : (ofPoint b.t : Spec b.B ⟶ R.line) ≫ i = inv p ≫ f.perfection R.p := by
    apply perfection.hom_ext
    change ((ofPoint b.t : Spec b.B ⟶ R.line) ≫ j ≫ _) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, Hom.perfection_proj,
      IsIso.inv_hom_id_assoc, corePerfection_proj, ofPoint_comp]
    suffices (j ≫ (Spec P).coreProj R.p).app b.t =
        (show P ⟶ b.B from CommAlgCat.ofHom (aeval b.π)) by
      rw [this]; rfl
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change (core.proj R.p b.B).hom (aeval b.t X) = aeval b.π X
    rw [aeval_X,aeval_X]; rfl
  have q : (ofPoint b.t : Spec b.B ⟶ R.line) = (inv p ≫ f.perfection R.p) ≫ inv i := by
    rw [← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [q]
  have hf : Flat f := locally_spec.mpr (elementaryFlat hb)
  exact (((OpenImm.of_isIso _).locally _).comp (hf.perfection R.p)).comp
    ((OpenImm.of_isIso _).locally _)

end TraitPoint.Admissible
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
