module

public import OAI.NumberTheory.Langlands.VClosed.VClosed
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import Mathlib.Topology.NoetherianSpace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.StalkBasic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
Closedness via specializing algebraically closed points to a V-closed ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valley
open AG AG.Space _root_.CategoryTheory IsLocalRing Set

variable {k : Type} [CommRing k]

lemma specialize {X : Space k} [IsScheme X] {K : Type} [Field K] [Algebra k K]
    [IsAlgClosed K] (x : X (CommAlgCat.of k K)) {p : X.Pt} (h : point x ⊥ ≤ p) :
    ∃ (V : CommAlgCat.{0} k) (_ : IsLocalRing V) (φ : V ⟶ CommAlgCat.of k K) (z : X V),
      VClosed V ∧ Function.Injective φ.hom ∧ X.map φ z = x ∧ point z (closedPoint _) = p := by
  let a := stalkLift p x (fun q => (Subsingleton.elim q ⊥).symm ▸ h)
  obtain ⟨V,m,hm⟩ := exists_factor_valuationRing (K:=K) a.hom.toRingHom
  let b := a.hom.toRingHom.codRestrict V.toSubring m
  let : Algebra k V := (b.comp (algebraMap k _)).toAlgebra
  let A := CommAlgCat.of k V
  let i : stalk p ⟶ A := CommAlgCat.ofHom ⟨b,fun _ => rfl⟩
  let j : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom ⟨V.toSubring.subtype,a.hom.commutes⟩
  refine ⟨A, inferInstance, j, X.map i (stalkPoint p), VClosed.of_frac (R:=V) K,
    Subtype.val_injective, ?_, (localHom_stalk_iff ..).mp hm⟩
  rw [← X.map_comp]
  change X.map a _ = _
  dsimp [a]
  exact map_stalkLift _ _ _

open TopologicalSpace

variable {X Y : Space k}

lemma algField (p : X.Pt) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (x : X (CommAlgCat.of k K)), point x ⊥ = p := by
  refine p.inductionField ?_
  intro K _ _ x
  let j : CommAlgCat.of k K ⟶ CommAlgCat.of k (AlgebraicClosure K) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k K _)
  exact ⟨_, inferInstance, inferInstance, inferInstance,
    X.map j x, (point_map ..).trans (congrArg _ (Subsingleton.elim ..))⟩

lemma spreads [NoetherianSpace Y.Pt] [QuasiSober Y.Pt] (f : Y ⟶ X) {s : Set Y.Pt}
    (hs : IsClosed s) {x : X.Pt} (hx : x ∈ closure (ptMap f '' s)) :
    ∃ y ∈ s, ptMap f y ≤ x := by
  obtain ⟨T,fin,c,i,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  have sub : ptMap f '' ⋃₀ T ⊆ ⋃ t ∈ T, closure (ptMap f '' t) := by
    rintro _ ⟨y,⟨t,h,hy⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨t,h,subset_closure ⟨_,hy,rfl⟩⟩
  obtain ⟨t,h,hx⟩ := mem_iUnion₂.mp (closure_minimal sub
    (fin.isClosed_biUnion fun _ _ => isClosed_closure) hx)
  obtain ⟨y,e⟩ := QuasiSober.sober (i t h) (c t h)
  change closure {y} = t at e
  subst t
  refine ⟨y,⟨_,h,subset_closure rfl⟩,pt_le_iff.mpr (closure_minimal ?_ isClosed_closure hx)⟩
  rw [← image_singleton]
  exact image_closure_subset_closure_image (continuous_ptMap f)

lemma closes [NoetherianSpace Y.Pt] [QuasiSober Y.Pt] [IsScheme X] (f : Y ⟶ X)
    {s : Set Y.Pt} (hs : IsClosed s)
    (test : ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
      (y : Y (CommAlgCat.of k K)), point y ⊥ ∈ s →
      ∀ (V : CommAlgCat.{0} k) [IsLocalRing V], VClosed V →
      ∀ φ : V ⟶ CommAlgCat.of k K, Function.Injective φ.hom →
      ∀ z : X V, X.map φ z = f.app y → point z (closedPoint _) ∈ ptMap f '' s) :
    IsClosed (ptMap f '' s) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨q,hq,h⟩ := spreads f hs hx
  obtain ⟨K,_,_,_,y,rfl⟩ := algField q
  rw [ptMap_point] at h
  obtain ⟨V,_,φ,z,v,i,e,rfl⟩ := specialize _ h
  exact test K y hq V v φ i z e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valley
