module

public import OAI.NumberTheory.Langlands.VClosed.VClosed
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ValuativeBasic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Probe

/-!
The properness test drops representability over valuation rings.
Given a chart lifting theorem over closed valuation rings
(used separately below), PQPProper maps satisfy the valuative criterion.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open Langlands

open Langlands.AG Space _root_.CategoryTheory Limits IsLocalRing Function
open scoped nonZeroDivisors

variable {k : Type} [Field k] {X Y : Space k} {A B T : CommAlgCat.{0} k}

private lemma pass {j : A ⟶ B} (hj : j.hom.toRingHom.Flat) :
    ∃ r : fracAlg A ⟶ fracAlg B, toFrac A ≫ r = j ≫ toFrac B := by
  have h : ∀ a : A⁰, IsUnit ((j ≫ toFrac B).hom a) := by
    let := j.hom.toRingHom.toAlgebra
    have : Module.Flat A B := hj
    intro a
    have ha : j.hom a ∈ B⁰ := by
      rw [mem_nonZeroDivisors_iff_right]
      intro b hab
      apply Module.Flat.isSMulRegular_of_nonZeroDivisors a.property
      dsimp only
      rw [smul_zero,Algebra.smul_def,mul_comm]
      exact hab
    exact IsLocalization.map_units (fracAlg B) (⟨_,ha⟩ : B⁰)
  refine ⟨CommAlgCat.ofHom (IsLocalization.liftAlgHom h), ?_⟩
  ext a
  change IsLocalization.liftAlgHom (S := fracAlg A) h (algebraMap _ _ a) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

private lemma fuse {a b : fracAlg A ⟶ B} (e : toFrac A ≫ a = toFrac A ≫ b) : a = b :=
  CommAlgCat.hom_ext <| IsLocalization.algHom_ext (A⁰) (congrArg (·.hom) e)

private lemma fair [IsDomain A] [ValuationRing A] [IsDomain B] [IsLocalRing B]
    (i : A ⟶ B) (hi : Injective i) (hl : IsLocalHom i.hom.toRingHom) :
    i.hom.toRingHom.Flat ∧ Surjective (primeMap i) := by
  let := i.hom.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap A B) := hl
  have h : Module.Flat A B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    refine ⟨?_⟩
    intro a ha x y h
    have hne : algebraMap A B a ≠ 0 :=
      (map_ne_zero_iff _ hi).mpr ha.ne_zero
    exact mul_left_cancel₀ hne (by simpa only [Algebra.smul_def] using h)
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨h,PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B)⟩

private lemma over (A : CommAlgCat.{0} k) [IsDomain A] [ValuationRing A] :
    ∃ (B : CommAlgCat.{0} k) (i : A ⟶ B), VClosed B ∧ Injective i ∧
      i.hom.toRingHom.Flat ∧ Surjective (primeMap i) := by
  let K := AlgebraicClosure (FractionRing A)
  let f := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
  obtain ⟨V,hV,hl⟩ := exists_factor_valuationRing f
  let g := f.codRestrict V.toSubring hV
  let : Algebra k V := (g.comp (algebraMap k A)).toAlgebra
  let i : A ⟶ CommAlgCat.of k V := CommAlgCat.ofHom ⟨g,fun _ => rfl⟩
  have hf : Injective f := (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)
  have hi : Injective i := fun _ _ e => hf (congrArg Subtype.val e)
  exact ⟨_,i,VClosed.of_frac (R := V) K,hi,fair i hi hl⟩

private lemma compare {f : X ⟶ Y} (sep : Separated f)
    (x : X (fracAlg A)) (y : Y A) {i : A ⟶ B} {r : fracAlg A ⟶ fracAlg B}
    (hr : toFrac A ≫ r = i ≫ toFrac B) {z : X B}
    (hx : X.map (toFrac B) z = X.map r x) (hy : f.app z = Y.map i y)
    (j k' : B ⟶ T) (hj : j.hom.toRingHom.Flat) (hk : k'.hom.toRingHom.Flat)
    (e : i ≫ j = i ≫ k') :
    X.map j z = X.map k' z := by
  have ht : Injective (toFrac T) := IsFractionRing.injective T (FractionRing T)
  refine probe_separated sep ht ?_ ?_
  · rw [f.naturality,f.naturality,hy,← Y.map_comp,← Y.map_comp,e]
  · obtain ⟨a,ha⟩ := pass hj
    obtain ⟨b,hb⟩ := pass hk
    have hab : r ≫ a = r ≫ b := fuse (by
      rw [← Category.assoc,hr,Category.assoc,ha,
        ← Category.assoc, e, Category.assoc,← hb,
        ← Category.assoc,← hr,Category.assoc])
    rw [← X.map_comp,← X.map_comp,← ha,← hb,X.map_comp,X.map_comp,hx,
      ← X.map_comp,← X.map_comp,hab]

private lemma glue [FpqcSheaf X] (z : X B) {i : A ⟶ B}
    (fi : i.hom.toRingHom.Flat) (si : Surjective (primeMap i))
    (h : ∀ {T : CommAlgCat.{0} k} (j k' : B ⟶ T),
      j.hom.toRingHom.Flat → k'.hom.toRingHom.Flat → i ≫ j = i ≫ k' →
      X.map j z = X.map k' z) :
    ∃ u : X A, X.map i u = z := by
  have sq := IsPushout.of_hasPushout i i
  have e := h _ _ (sq.flip.ring_flat fi) (sq.ring_flat fi) sq.w
  let c : FlatCover A :=
    { I := Unit
      B := fun _ => B
      f := fun _ => i
      flat := fun _ => fi
      cover := fun p => ⟨(),si p⟩ }
  refine Exists.elim (FpqcSheaf.exists_point (X := X) (A := A)
    (fun φ x => ∃ j, i ≫ j = φ ∧ X.map j z = x) ?_ ?_ ?_)
    (fun u hu => ⟨u,hu _ _ ⟨_,Category.comp_id _,X.map_id _⟩⟩)
  · rintro _ _ a _ _ ⟨j,rfl,rfl⟩
    exact ⟨_,(Category.assoc _ _ _).symm,X.map_comp ..⟩
  · rintro _ _ _ _ ⟨j,rfl,rfl⟩ ⟨k',hk,rfl⟩
    let d := pushout.desc j k' hk.symm
    have := congrArg (X.map d) e
    simpa only [← X.map_comp,d,pushout.inl_desc,pushout.inr_desc] using this
  · exact ⟨c,fun _ _ j => ⟨X.map j z,j,rfl,rfl⟩⟩

variable [ChartedAPI k]

private lemma liftclosed {f : X ⟶ Y} (hf : PQPProper f)
    {T : Space k} (ht : PerfectQP T) (g : T ⟶ Y)
    [IsDomain B] [ValuationRing B]
    (x : X (fracAlg B)) (y : T B) (h : f.app x = Y.map (toFrac B) (g.app y)) :
    ∃ z : X B, X.map (toFrac B) z = x ∧ f.app z = g.app y := by
  have sq := pb.isPullback f g
  have := ht.qcSepScheme
  have := (hf.rep sq ht).qcSepScheme
  have val : ValuativeExistence (pb.snd f g) := (hf.base sq).universallyClosed.valuativeExistence (representable _)
  rw [← g.naturality] at h
  obtain ⟨z,hz,e⟩ := val ⟨(x,T.map (toFrac B) y),h⟩ y rfl
  exact ⟨z.1.1,congrArg (·.1.1) hz,z.2.trans (congrArg g.app e)⟩

lemma valTest {f : X ⟶ Y} (hx : Charted X) (hy : Charted Y) (hf : PQPProper f)
    (lift : ∀ (B : CommAlgCat.{0} k), VClosed B → ∀ y : Y B,
      ∃ (T : Space k) (g : T ⟶ Y), PerfectQP T ∧ ∃ y', g.app y' = y) :
    ValuativeExistence f := by
  intro A _ _ x y h
  obtain ⟨B,i,hB,hi,fi,si⟩ := over A
  have := hB.domain
  have := hB.valuation
  obtain ⟨r,hr⟩ := pass fi
  obtain ⟨T,g,ht,b,hb⟩ := lift B hB (Y.map i y)
  obtain ⟨z,hz,e⟩ := liftclosed hf ht g (X.map r x) b (by
    rw [f.naturality,h,hb,← Y.map_comp,hr,Y.map_comp])
  rw [hb] at e
  have := hx.fpqcSheaf
  obtain ⟨u,hu⟩ := glue z fi si (fun _ _ => compare hf.separated x y hr hz e _ _)
  have eu : f.app u = y := probe_of_surj hy.diagonal hi si (by rw [← f.naturality,hu,e])
  have inj : Injective r := r.hom.injective
  refine ⟨u,probe_separated hf.separated inj ?_ ?_,eu⟩
  · rw [f.naturality,h,eu]
  · rw [← X.map_comp,hr,X.map_comp,hu,hz]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
