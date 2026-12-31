module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.AlgebraicGeometry.Langlands.CFF.Net
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectLift
import OAI.AlgebraicGeometry.Langlands.CFF.Affine

/-! Finite support over perfect local rings. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open AG Space _root_.CategoryTheory Set IsLocalRing Function

variable {k : Type} [Field k] {A : CommAlgCat.{0} k} {X : Space k}

lemma supported {C : CommAlgCat.{0} k} [Algebra.FiniteType k C] (f : C ⟶ A) :
    ∃ U : Set A, U.Finite ∧ ∀ {B : CommAlgCat.{0} k} (i : B ⟶ A),
      Injective i → U ⊆ range i → ∃ g, g ≫ i = f := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := C)
  refine ⟨f '' ↑s,s.finite_toSet.image _, ?_⟩
  intro B i hi h
  have hh : ⊤ ≤ i.hom.range.comap f.hom := by
    rw [← hs]
    exact Algebra.adjoin_le fun _ hx => h (mem_image_of_mem _ hx)
  let j : C →ₐ[k] i.hom.range := f.hom.codRestrict _ (fun x => hh Algebra.mem_top)
  let e := AlgEquiv.ofInjective i.hom hi
  refine ⟨CommAlgCat.ofHom (e.symm.toAlgHom.comp j),?_⟩
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply (j x))

private lemma supportedQP₀ [IsLocalRing A] [QP X] (x : X A) :
    ∃ U : Set A, U.Finite ∧ ∀ {B : CommAlgCat.{0} k} (i : B ⟶ A),
      Injective i → U ⊆ range i → ∃ z, X.map i z = x := by
  obtain ⟨C,c,hc,h,_⟩ := IsScheme.exists_chart_subset isOpen_univ
    (mem_univ (point x (closedPoint _)))
  obtain ⟨f,hf⟩ := hc.exists_lift_localRing x (by rwa [range_ptMap_ofPoint])
  have := (QP.finiteType X).locallyFiniteType.finiteType_chart hc
  obtain ⟨U,hu,e⟩ := supported f
  refine ⟨U,hu,fun i hi h => ?_⟩
  obtain ⟨g,hg⟩ := e i hi h
  exact ⟨X.map g c, by rw [← X.map_comp,hg]; exact hf⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [PerfectRing A p]

lemma supportedQP [IsLocalRing A] (hx : PerfectQP X) (x : X A) :
    ∃ U : Set A, U.Finite ∧ ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (i : B ⟶ A),
      Injective i → U ⊆ range i → ∃ z, X.map i z = x := by
  obtain ⟨Y,hY,⟨e⟩⟩ := hx.exists_model p
  let f := e.hom ≫ perfection.proj p Y
  obtain ⟨U,hu,h⟩ := supportedQP₀ (f.app x)
  have bi {B : CommAlgCat.{0} k} [PerfectRing B p] : Bijective (f.app (A := B)) :=
    (perfection.proj_bijective ..).comp (equivOfIso e B).bijective
  refine ⟨U,hu, ?_⟩
  intro B _ i hi gi
  obtain ⟨z,hz⟩ := h i hi gi
  obtain ⟨w,rfl⟩ := bi.surjective z
  exact ⟨w,bi.injective ((f.naturality ..).trans hz)⟩

variable [IsAlgClosed k] (D : CFF.FunctionField k)

omit [PerfectRing k p] in
lemma supportedReg (T : Finset D.Places) (f : D.Reg T ⟶ A) :
    ∃ U : Set A, U.Finite ∧ ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (i : B ⟶ A),
      Injective i → U ⊆ range i → ∃ g, g ≫ i = f := by
  have := CFF.finiteType_affine T.finite_toSet
  let c : CommAlgCat.of k _ ⟶ D.Reg T := CommAlgCat.ofHom (D.inclReg T)
  obtain ⟨U,hu,h⟩ := supported (c ≫ f)
  refine ⟨U,hu, ?_⟩
  intro B _ i hi hU
  obtain ⟨g,hg⟩ := h i hi hU
  refine ⟨CommAlgCat.ofHom (D.liftReg p g.hom),CommAlgCat.hom_ext ?_⟩
  apply D.homReg_ext p
  intro y
  change i ((D.liftReg p g.hom) _) = _
  rw [D.liftReg_incl]
  exact congrArg (fun a : CommAlgCat.of k _ ⟶ A => a y) hg

open IntermediateField

omit [PerfectRing k p] in
lemma supportedGen {K : Type} [Field K] [Algebra k K] [PerfectRing K p]
    (f : D.Gen ⟶ CommAlgCat.of k K) :
    ∃ U : Set K, U.Finite ∧
      ∀ {L : Type} [Field L] [Algebra k L] [PerfectRing L p]
        (i : CommAlgCat.of k L ⟶ CommAlgCat.of k K),
        U ⊆ range i → ∃ g, g ≫ i = f := by
  have : Algebra.EssFiniteType k D.F := by
    obtain ⟨t,_,h⟩ := CFF.Curve.exists_gen (k := k) (F := D.F)
    have : Algebra.EssFiniteType k k⟮t⟯ := by
      rw [essFiniteType_iff]
      exact ⟨{t}, by rw [Finset.coe_singleton]⟩
    exact .comp k k⟮t⟯ D.F
  obtain ⟨s,hs⟩ := fg_top k D.F
  let F := f.hom.comp D.incl
  refine ⟨F '' ↑s,s.finite_toSet.image _, ?_⟩
  intro L _ _ _ i hi
  have hh : ⊤ ≤ i.hom.fieldRange.comap F := by
    rw [← hs]
    exact adjoin_le_iff.mpr fun _ h => hi (mem_image_of_mem _ h)
  let g : D.F →ₐ[k] i.hom.range := F.codRestrict _ fun x => hh mem_top
  let e := AlgEquiv.ofInjective i.hom i.hom.injective
  refine ⟨CommAlgCat.ofHom (D.lift p (e.symm.toAlgHom.comp g)),CommAlgCat.hom_ext ?_⟩
  apply D.hom_ext p
  intro y
  change i ((D.lift p _) _) = _
  rw [D.lift_incl]
  exact congrArg Subtype.val (e.apply_symm_apply (g y))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
