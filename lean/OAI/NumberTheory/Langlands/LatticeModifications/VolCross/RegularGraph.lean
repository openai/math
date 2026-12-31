module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryBasic
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Relation
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.StalkBasic
import Mathlib.RingTheory.Regular.Flat

/-!
# Exceptional equation in graph is regular

On the ambient projective bundle the sequence defining the center is
still regular. Descend to incidence: membership imposes equations
α(ker q)=0; hence a non-zero-divisor by the Koszul calculation.
-/

noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross

open Langlands
open Langlands.AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

/-- Lifting over a flat scheme, through a flat extension of a specified
base ring. -/
lemma flat_test {f : T ⟶ U} (hf : Flat f)
    {x : U A} {y : T B} [IsLocalRing B] (φ : A ⟶ B)
    (h : U.map φ x = f.app y) :
    ∃ (S : CommAlgCat.{0} k) (_ : IsLocalRing S) (z : T S) (i : A ⟶ S) (j : S ⟶ B),
      U.map i x = f.app z ∧ i.hom.toRingHom.Flat ∧ T.map j z = y := by
  let Y := pb f (ofPoint x)
  let a := pb.fst f (ofPoint x)
  let b := pb.snd f (ofPoint x)
  have sq := pb.isPullback f (ofPoint x)
  have : IsScheme Y := hf.representable sq
  obtain ⟨w, rfl, -⟩ := sq.exists_app y φ h.symm
  obtain ⟨C, t, ht, q, he⟩ := IsScheme.exists_chart (point w (IsLocalRing.closedPoint _))
  let t' := Y.map (toAt q) t
  have st : IsStalk (point t q) t' := isStalk_open ht ht.pt.isEmbedding q
  obtain ⟨j, hj⟩ := st.lift w (fun _ => he.symm ▸ point_le_closed ..)
  refine ⟨atAlg q, inferInstance, a.app t', b.app t', j, (sq.w_app t').symm, ?_, ?_⟩
  · have hflat : (show A ⟶ C from b.app t).hom.toRingHom.Flat :=
      (hf.base sq).onCharts t ht
    have e : b.app t' = (show A ⟶ C from b.app t) ≫ toAt q :=
      b.naturality (toAt q) t
    rw [e]
    exact RingHom.Flat.comp hflat (flat_toLoc q.asIdeal.primeCompl)
  · rw [← a.naturality, hj]

namespace Inc

variable {M : QC U} {X : Line U} {a : M ⟶ X.sheaf}

lemma RegularAt.map {x : U A} {y : U B} (h : RegularAt X a x)
    (φ : A ⟶ B) (hf : φ.hom.toRingHom.Flat) (hb : U.map φ x = y) :
    RegularAt X a y := by
  obtain ⟨e, l, hl, hr⟩ := h
  refine ⟨e.map φ hb, l.map (M.map φ hb), top_unique ?_, ?_⟩
  · rw [← (M.isBC φ hb).spanMap_top, spanMap_le]
    apply hl.ge.trans
    exact Submodule.span_le.mpr (fun v hv => Submodule.subset_span (List.mem_map_of_mem hv))
  · let := φ.hom.toRingHom.toAlgebra
    have : Module.Flat A B := hf
    simp only [List.map_map, Function.comp_def, QC.Hom.naturality, Line.Frame.coeff_map]
    have hr' := hr.of_flat (S := B)
    rw [List.map_map] at hr'
    exact hr'

section Slice

variable {x : ProjB M A}

def coeffMap (a : M ⟶ X.sheaf) {w : U A} (e : X.Frame w) :
    M.obj w →ₗ[A] A :=
  e.coeffL.toLinearMap.comp (a.appL w)

lemma locus_map (a : M ⟶ X.sheaf) (e : X.Frame x.base) (φ : A ⟶ B) :
    (locus a).mem ((ProjB M).map φ x) ↔
      x.pt.kernel.map (coeffMap a e) ≤ RingHom.ker φ.hom := by
  change ((ProjB M).map φ x).pt.kernel ≤ _ ↔ _
  rw [← Grass.kernel_map_eq (x := x) (φ := φ) rfl, spanMap_le,
    Submodule.map_le_iff_le_comap]
  have hb := Grass.base_map_eq (x := x) (φ := φ) rfl
  suffices he : ∀ v : M.obj x.base,
      a.app _ (M.map φ hb v) = 0 ↔ φ (e.coeff (a.app x.base v)) = 0 from
    ⟨fun h v hv => (he v).mp (h hv), fun h v hv => (he v).mpr (h hv)⟩
  intro v
  rw [QC.Hom.naturality, ← (e.map φ hb).coeff_injective.eq_iff, e.coeff_map,
    Line.Frame.coeff_zero]

def coeffQ (d : (taut M).Frame x) : M.obj x.base →ₗ[A] A :=
  d.coeffL.toLinearMap.comp ((Grass.q M 1).appL x)

variable (a)

def scalar (y : (locus a).space A) (d : (taut M).Frame y.1) (e : X.Frame y.1.base) : A :=
  e.coeff ((h a).app y d.vec)

lemma scalar_eq (y : (locus a).space A) (d : (taut M).Frame y.1)
    (e : X.Frame y.1.base) (v : M.obj y.1.base) :
    e.coeff (a.app _ v) = scalar a y d e * d.coeff ((Grass.q M 1).app y.1 v) := by
  rw [← h_q]
  let d' : (D a).Frame y := ⟨d.coeffL⟩
  let e' : (X.pull (proj a)).Frame y := ⟨e.coeffL⟩
  exact coeff_app (a := h a) d' e' _

lemma scalar_map (d : (taut M).Frame x) (e : X.Frame x.base)
    (φ : A ⟶ B) (y : (locus a).space B) (hy : (ProjB M).map φ x = y.1)
    (v : M.obj x.base) :
    φ (coeffMap a e v) =
      scalar a y (d.map φ hy) (e.map φ (Grass.base_map_eq hy)) * φ (coeffQ d v) := by
  have hb := Grass.base_map_eq hy
  have eq : (Grass.q M 1).app y.1 (M.map φ hb v) =
      (taut M).sheaf.map φ hy ((Grass.q M 1).app x v) :=
    (Grass.q M 1).naturality φ hy v
  have hs := scalar_eq a y (d.map φ hy) (e.map φ hb) (M.map φ hb v)
  erw [eq, d.coeff_map, a.naturality, e.coeff_map] at hs
  exact hs

end Slice

def LiftReg (a : M ⟶ X.sheaf) (x : (locus a).space B) : Prop :=
  ∃ (A : CommAlgCat.{0} k) (j : A ⟶ B) (y : (locus a).space A)
    (d : (taut M).Frame y.1) (e : X.Frame y.1.base),
    (locus a).space.map j y = x ∧ IsRegular (scalar a y d e)

/-- Lift the given graph point x through the incidence equations
on a regular ambient test z. -/
lemma liftReg_of_seq [IsLocalRing A] {z : ProjB M A}
    (h : RegularAt X a z.base) (x : (locus a).space B)
    (j : A ⟶ B) (hj : (ProjB M).map j z = x.1) :
    LiftReg a x := by
  obtain ⟨d⟩ := Line.Frame.nonempty (taut M) z
  obtain ⟨e, l, hl, hr⟩ := h
  let J : Ideal A := z.pt.kernel.map (coeffMap a e)
  obtain ⟨C, φ, hs, hk⟩ := exists_quotient J
  let y : (locus a).space C :=
    ⟨(ProjB M).map φ z, (locus_map a e φ).mpr hk.ge⟩
  obtain ⟨i, rfl⟩ := (ker_le_iff_factor hs j).mp
    (hk.le.trans ((locus_map a e j).mp (hj.symm ▸ x.2)))
  have hy : (ProjB M).map φ z = y.1 := rfl
  refine ⟨C, i, y, d.map φ hy, e.map φ (Grass.base_map_eq hy),
    Subtype.ext (((ProjB M).map_comp φ i z).symm.trans hj), ?_⟩

  apply (Commute.isRegular_iff (Commute.all _)).mpr
  have surj : Function.Surjective (coeffQ d) :=
    d.coeffL.surjective.comp (Grass.surjective_q M 1 z)
  refine exception_regular (a := coeffMap a e) hl hr (coeffQ d) surj
    φ.hom.toRingHom hs ?_ _ (scalar_map a d e φ y hy)
  intro r hφ
  obtain ⟨v, hv, hvr⟩ := (show r ∈ J from hk.le hφ)
  rw [← Grass.ker_q] at hv
  refine ⟨v, ?_, hvr⟩
  have hv' : (Grass.q M 1).app z v = 0 := hv
  exact (congrArg d.coeff hv').trans d.coeff_zero

lemma liftReg_of_surj [IsLocalRing A] [IsLocalRing B]
    {z : U A} (h : Function.Surjective (a.app z))
    (x : (locus a).space B) (j : A ⟶ B) (hj : U.map j z = x.1.base) :
    LiftReg a x := by
  obtain ⟨d⟩ := Line.Frame.nonempty (taut M) x.1
  obtain ⟨e⟩ := Line.Frame.nonempty X z
  obtain ⟨v, hv⟩ := h e.vec
  refine ⟨B, 𝟙 _, x, d, e.map j hj, (locus a).space.map_id _, ?_⟩
  have hs := scalar_eq a x d (e.map j hj) (M.map j hj v)
  rw [a.naturality, hv, e.coeff_map, e.coeff_vec, map_one] at hs
  exact (isUnit_iff_exists_inv.mpr ⟨_, hs.symm⟩).isRegular

lemma regular [Grass.API] [IsScheme U] (hM : M.IsBundle)
    (h : ∀ p : U.Pt, Function.Surjective (a.app (stalkPoint p)) ∨
      RegularAt X a (stalkPoint p)) :
    RegularMap (D a) (X.pull (proj a)) (Inc.h a) := by
  intro A _ x
  suffices g : LiftReg a x by
    obtain ⟨B, j, y, d, e, hj, hr⟩ := g
    exact ⟨B, j, y, ⟨d.coeffL⟩, ⟨e.coeffL⟩, hj, hr⟩
  let p := point x.1.base (IsLocalRing.closedPoint _)
  obtain ⟨φ, hφ⟩ := (isStalk p).lift _ (point_le_closed x.1.base)
  rcases h p with h | h
  · exact liftReg_of_surj h x φ hφ
  · obtain ⟨B, hB, z, i, j, hi, hf, hj⟩ :=
      flat_test (Grass.smooth_π hM 1).flat (y := x.1) φ hφ
    exact liftReg_of_seq (z := z) (h.map i hf hi) x j hj

end Inc

public lemma Frame.Regular.regularGraph [Grass.API] {F : Frame m U} (H : F.Regular) :
    F.RegularGraph := by
  have : IsScheme U := H.good.proper.finiteType.locallyFiniteType.representable.scheme
  exact Inc.regular F.y.krk.isBundle H.seq

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
