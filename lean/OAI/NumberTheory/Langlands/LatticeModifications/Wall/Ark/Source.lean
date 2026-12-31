module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Basin
public import OAI.NumberTheory.Langlands.AG.Trdeg
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Field models, and valuative centering at a strict specialization. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory AG Space

variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
  {X : Space k}

lemma source (hx : LocallyFiniteExpansion (toPt X)) (x : X.Pt) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K),
      (Algebra.trdeg k K).toENat = dimCl x ∧
      ∃ s : X (CommAlgCat.of k K), point s ⊥ = x := by
  let K := AlgebraicClosure (residue x)
  let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom k (residue x) K)
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, X.map i (residuePoint x), ?_⟩
  · rw [hx.dimCl_eq_trdeg,← trdeg_add_eq k (residue x) (A := K),
      trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic (residue x) K),add_zero]
  · rw [point_map,point_residuePoint]

lemma sourceLift [IsAlgClosed K] (hx : LocallyFiniteExpansion (toPt X))
    {x : X.Pt} (s : X (CommAlgCat.of k L)) (hs : point s ⊥ = x)
    (hd : (Algebra.trdeg k L).toENat = dimCl x)
    (t : X (CommAlgCat.of k K)) (ht : point t ⊥ = x) :
    ∃ f, X.map f s = t := by
  have := hx.scheme
  obtain ⟨i,hi⟩ := residue_lift x s (fun p => by rwa [Subsingleton.elim p ⊥])
  obtain ⟨j,hj⟩ := residue_lift x t (fun p => by rwa [Subsingleton.elim p ⊥])
  let : Algebra (residue x) L := i.hom.toRingHom.toAlgebra
  let : Algebra (residue x) K := j.hom.toRingHom.toAlgebra
  have : IsScalarTower k (residue x) L := .of_algebraMap_eq (fun a => (i.hom.commutes a).symm)
  have : IsScalarTower k (residue x) K := .of_algebraMap_eq (fun a => (j.hom.commutes a).symm)
  rw [← trdeg_add_eq k (residue x) (A := L),map_add,← hx.dimCl_eq_trdeg] at hd
  have : Algebra.IsAlgebraic (residue x) L := trdeg_eq_zero_iff.mp (Cardinal.toENat_eq_zero.mp (by
    exact ENat.add_right_injective_of_ne_top (hx.dimCl_lt_top x).ne (hd.trans (add_zero _).symm)))
  let f : L →ₐ[residue x] K := IsAlgClosed.lift
  have e : i ≫ CommAlgCat.ofHom (f.restrictScalars k) = j := by
    ext a
    exact f.commutes a
  exact ⟨_,by rw [← hi,← X.map_comp,e,hj]⟩

lemma liftDim [IsAlgClosed K] {Y : Space k}
    (hx : LocallyFiniteExpansion (toPt X)) (hy : LocallyFiniteExpansion (toPt Y))
    (m : X ⟶ Y) (x : X.Pt) (e : dimCl x = dimCl (ptMap m x))
    (t : Y (CommAlgCat.of k K)) (ht : point t ⊥ = ptMap m x) :
    ∃ u, point u ⊥ = x ∧ m.app u = t := by
  obtain ⟨L,_,_,_,d,s,rfl⟩ := source hx x
  obtain ⟨i,h⟩ := sourceLift hy (m.app s) (ptMap_point ..).symm (d.trans e) t ht
  refine ⟨X.map i s, ?_, (m.naturality ..).trans h⟩
  rw [point_map,Subsingleton.elim (primeMap i ⊥) ⊥]

open IsLocalRing

/-- A strict specialization is witnessed by a nontrivial valuation ring.
As in `AG.ValuativeCriterion`, dominate the stalk. -/
lemma shave [IsScheme X] (s : X (CommAlgCat.of k K)) (y : X.Pt)
    (h : point s ⊥ ⤳ y) (ne : point s ⊥ ≠ y) :
    ∃ V : CFF.Place k K, ∃ t : X (Bay V),
      point t (closedPoint _) = y ∧ X.map (sea V) t = s := by
  obtain ⟨a,ha⟩ := (isStalk y).lift s (fun p => by rw [Subsingleton.elim p ⊥]; exact h)
  obtain ⟨V,hV,hl⟩ := exists_factor_valuationRing a.hom.toRingHom
  let S : Subalgebra k K := { V.toSubring with
    algebraMap_mem' := fun x => by rw [← a.hom.commutes]; exact hV _ }
  have : IsLocalRing S := inferInstanceAs (IsLocalRing V)
  let b : stalk y ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (a.hom.codRestrict S hV)
  let i := CommAlgCat.ofHom S.val
  let t := X.map b (stalkPoint y)
  have cen : point t (closedPoint _) = y := (localHom_stalk_iff ..).mp hl
  have gen : X.map i t = s := (X.map_comp ..).symm.trans ha
  have prop : S ≠ ⊤ := by
    intro e
    apply ne
    have : IsLocalHom i.hom.toRingHom := by
      refine ⟨fun x hx => ?_⟩
      obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hx
      exact isUnit_iff_exists_inv.mpr ⟨⟨z,by rw [e]; trivial⟩,Subtype.ext hz⟩
    have r : primeMap i ⊥ = closedPoint _ :=
      (congrArg _ (Subsingleton.elim ..)).trans (comap_closedPoint i.hom.toRingHom)
    rw [← gen,point_map,r,cen]
  exact ⟨⟨S,prop,V.mem_or_inv_mem⟩,t,cen,gen⟩

lemma strict (hx : LocallyFiniteExpansion (toPt X)) {x y : X.Pt} (h : x < y) :
    dimCl y < dimCl x :=
  ((ENat.lt_add_one_iff (hx.dimCl_lt_top y).ne).mpr le_rfl).trans_le (dimCl_add_one_le h)

/-- Centered curve through a closed point. -/
lemma stream (hx : LocallyFiniteExpansion (toPt X)) {x y : X.Pt}
    (h : x ≤ y) (pos : 0 < dimCl x) (zero : dimCl y = 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K),
      Algebra.trdeg k K = 1 ∧
      ∃ (V : CFF.Place k K) (t : X (Bay V)),
        point t (closedPoint _) = y ∧
        x ≤ point (X.map (sea V) t) ⊥ ∧ dimCl (point (X.map (sea V) t) ⊥) = 1 := by
  let w := InvImage.wf (dimCl (X := X)) wellFounded_lt
  let s := Set.Ico x y
  have sn : s.Nonempty := ⟨x,le_rfl,lt_of_le_not_ge h (fun h =>
    pos.not_ge ((dimCl_le h).trans zero.le))⟩
  let u := w.min s sn
  obtain ⟨xu,uy⟩ : x ≤ u ∧ u < y := w.min_mem s sn
  have cov : u ⋖ y := ⟨uy,by
    intro v uv vy
    exact w.not_lt_min s ⟨xu.trans uv.le,vy⟩ (strict hx uv)⟩
  have d : dimCl u = 1 := by rw [hx.dimCl_covBy cov,zero,zero_add]
  obtain ⟨K,_,_,_,dk,g,e⟩ := source hx u
  have gy : point g ⊥ < y := e.symm ▸ uy
  have := hx.scheme
  obtain ⟨V,t,c,r⟩ := shave g y gy.le gy.ne
  refine ⟨K,_,_,inferInstance,Cardinal.toENat_eq_one.mp (dk.trans d),V,t,c,?_⟩
  rw [r,e]
  exact ⟨xu,d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
