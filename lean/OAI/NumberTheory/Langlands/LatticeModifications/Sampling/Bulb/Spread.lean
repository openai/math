module

public import OAI.NumberTheory.Langlands.Fpqc
public import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Spreading an étale algebra along a union, remembering elements
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open Langlands

open _root_.CategoryTheory Langlands.AG Space

open Function TensorProduct

variable {k : Type} [CommRing k]
variable {A B C D : CommAlgCat.{0} k}

public lemma base_inj {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (hf : Injective f.hom) (hg : g.hom.toRingHom.Flat) :
    Injective j.hom := by
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  let := i.hom.toRingHom.toAlgebra
  let := j.hom.toRingHom.toAlgebra
  let := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C D := .of_algebraMap_eq fun x => congrArg (·.hom x) sq.w
  have : Algebra.IsPushout A B C D := CommRingCat.isPushout_iff_isPushout.mp sq.cr
  have : Module.Flat A C := hg
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).mpr hf
  intro x y e
  apply Module.Flat.tensorProduct_mk_injective A C B
  apply (Algebra.IsPushout.equiv A B C D).injective
  simp only [mk_apply, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  exact e

private lemma model {i : B ⟶ D} (hi : i.hom.toRingHom.Etale) :
    ∃ (A : Subalgebra k B) (_ : A.FG)
      (C : CommAlgCat.{0} k) (g : CommAlgCat.of k A ⟶ C) (j : C ⟶ D),
      g.hom.toRingHom.Etale ∧ IsPushout (CommAlgCat.ofHom A.val) g i j := by
  let := i.hom.toRingHom.toAlgebra
  have : IsScalarTower k B D := .of_algebraMap_eq (fun x => (i.hom.commutes x).symm)
  have : Algebra.Etale B D := hi
  obtain ⟨A, C, _, _, fg, et, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg k B D
  let := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun _ => rfl
  let j := (e.symm.restrictScalars A).toAlgHom.comp Algebra.TensorProduct.includeRight
  let := j.toRingHom.toAlgebra
  have : IsScalarTower A C D := .of_algebraMap_eq (fun x => (j.commutes x).symm)
  have := IsScalarTower.to₁₂₄ k A B D
  have := IsScalarTower.to₁₃₄ k A C D
  exact ⟨A, fg, .of k C,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k C D), RingHom.etale_algebraMap.mpr et,
    isPushout_cr.mpr (CommRingCat.isPushout_iff_isPushout.mpr
      (show Algebra.IsPushout A B C D from ⟨.of_equiv e.symm.toLinearEquiv (fun _ => rfl)⟩))⟩

private lemma finite_inputs {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (d : D) :
    ∃ s : Set B, s.Finite ∧ ∀ L : Subalgebra k D,
      (∀ b ∈ s, i.hom b ∈ L) → (∀ c, j.hom c ∈ L) → d ∈ L := by
  let S : Subalgebra k D := {
    carrier := {d | ∃ s : Set B, s.Finite ∧ ∀ L : Subalgebra k D,
      (∀ b ∈ s, i.hom b ∈ L) → (∀ c, j.hom c ∈ L) → d ∈ L}
    algebraMap_mem' x := ⟨_, Set.finite_empty, fun L _ _ => L.algebraMap_mem x⟩
    add_mem' := by
      rintro _ _ ⟨s, hs, x⟩ ⟨t, ht, y⟩
      exact ⟨_, hs.union ht, fun L a b => L.add_mem
        (x L (fun _ h => a _ (.inl h)) b) (y L (fun _ h => a _ (.inr h)) b)⟩
    mul_mem' := by
      rintro _ _ ⟨s, hs, x⟩ ⟨t, ht, y⟩
      exact ⟨_, hs.union ht, fun L a b => L.mul_mem
        (x L (fun _ h => a _ (.inl h)) b) (y L (fun _ h => a _ (.inr h)) b)⟩ }
  let i' : B ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom (i.hom.codRestrict S (fun b =>
      ⟨_, Set.finite_singleton b, fun _ h _ => h b rfl⟩))
  let j' : C ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom (j.hom.codRestrict S (fun c =>
      ⟨_, Set.finite_empty, fun _ _ h => h c⟩))
  obtain ⟨u, hu, hu'⟩ := sq.exists_desc i' j' (CommAlgCat.hom_ext (AlgHom.ext fun x =>
    Subtype.ext (congrArg (·.hom x) sq.w)))
  have e : u ≫ CommAlgCat.ofHom S.val = 𝟙 _ :=
    sq.hom_ext (by rw [← Category.assoc, hu]; rfl) (by rw [← Category.assoc, hu']; rfl)
  have w : (u.hom d).val = d := congrArg (·.hom d) e
  rw [← w]
  exact (u.hom d).property

open Limits

public lemma spread {i : B ⟶ D} (hi : i.hom.toRingHom.Etale)
    {s : Set D} (hs : s.Finite) :
    ∃ t : Set B, t.Finite ∧
      ∀ {E : CommAlgCat.{0} k} (e : E ⟶ B), Injective e.hom →
        t ⊆ e.hom.range →
        ∃ (F : CommAlgCat.{0} k) (g : E ⟶ F) (j : F ⟶ D),
          IsPushout e g i j ∧ g.hom.toRingHom.Etale ∧ Injective j.hom ∧ s ⊆ j.hom.range := by
  obtain ⟨A, ⟨l, hl⟩, C, h, j, hh, sq⟩ := model hi
  choose u hu hit using finite_inputs sq
  refine ⟨_, l.finite_toSet.union (hs.biUnion (fun d _ => hu d)), ?_⟩
  intro E e inj mem
  have le : A ≤ e.hom.range := by rw [← hl]; exact Algebra.adjoin_le (fun _ h => mem (.inl h))
  let r := AlgEquiv.ofInjective e.hom inj
  let a : CommAlgCat.of k A ⟶ E :=
    CommAlgCat.ofHom (r.symm.toAlgHom.comp (Subalgebra.inclusion le))
  have eq : a ≫ e = CommAlgCat.ofHom A.val :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => congrArg Subtype.val
      (r.apply_symm_apply (Subalgebra.inclusion le x)))
  rw [← eq] at sq
  have q := IsPushout.of_hasPushout a h
  obtain ⟨v, hv, hv'⟩ := q.exists_desc (e ≫ i) j ((Category.assoc ..).symm.trans sq.w)
  rw [← hv'] at sq
  have q' := IsPushout.of_left sq hv.symm q
  have et : Etale (Spec.map h) := locally_spec.mpr hh
  have et' := et.base q.spec.flip
  refine ⟨_, _, _, q', et'.spec, base_inj q' inj et'.smooth.flat.spec,
    fun d hd => hit d _ (fun b hb => ?_) (fun c => ?_)⟩
  · obtain ⟨x, rfl⟩ := mem (Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, hb⟩))
    exact ⟨_, congrArg (·.hom x) hv⟩
  · exact ⟨_, congrArg (·.hom c) hv'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
