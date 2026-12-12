module

public import OAI.NumberTheory.Transcendence.Eff.FP
public import OAI.NumberTheory.Transcendence.Eff.AbData
public import OAI.NumberTheory.Transcendence.Eff.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Computing finitely generated abelian groups given FP data

Use the structure theorem and search among standard products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FP
open Module

lemma prod :
    Can (ALL (R : Type) [CommRing R] [ERep R], PM R M N, data R (M × N)) := by
  eff_intro' R M N +_
  eff_split
  · eff
  eff_split
  · eff_via LinearMap.range (LinearMap.inl R M N) ⊔ LinearMap.range (LinearMap.inr R M N)
    · eff
    · refine top_unique fun ⟨x,y⟩ _ => Submodule.mem_sup.mpr
        ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, ?_⟩
      simp
  eff_intro' U +_
  eff_enum fun p : (M →ₗ[R] U) × (N →ₗ[R] U) => p.1.coprod p.2
  · exact fun f => ⟨⟨f.comp (.inl ..), f.comp (.inr ..)⟩,
      LinearMap.ext fun ⟨x,y⟩ => by simp⟩
  · eff
  · eff

local macro "TGROUP " T:ident ", " t:term : term =>
  `(ALL ($T:ident : Type) [AddCommGroup $T] [ERep $T],
      finData $T ⟶ₑ addGroupOps $T ⟶ₑ $t)

lemma finite_group : Can (TGROUP T, data ℤ T) := by
  eff_intro' T +_ +_
  eff_split
  · eff
  eff_split
  · rw [← Submodule.span_univ]
    eff
  eff_intro U _ mU _ _
  obtain rfl : mU = AddCommGroup.toIntModule U := Subsingleton.elim ..
  eff_enum fun f : { f : T → U // f 0 = 0 ∧ ∀ x y, f (x+y) = f x + f y } =>
    (AddMonoidHom.mk ⟨f.val,f.property.1⟩ f.property.2).toIntLinearMap
  · exact fun f => ⟨⟨_, map_zero f, map_add f⟩, rfl⟩
  · eff
  · eff_intro f
    eff_change getE f.val
    eff

lemma standard_data :
    Can (TGROUP T, INPUT n, data ℤ ((Fin n → ℤ) × T)) := by
  eff_intro' T n
  eff_apply prod
  · eff_apply free <;> eff
  · eff [finite_group]

private lemma standard_torsion (n : ℕ) {T : Type} [AddCommGroup T] [Fintype T]
    (x : (Fin n → ℤ) × T) :
    x ∈ AddCommGroup.torsion _ ↔ x.1 = 0 := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨r, hr, e⟩
    exact (smul_eq_zero.mp (show r • x.1 = 0 from congrArg Prod.fst e)).resolve_left hr
  · intro h
    obtain ⟨r,hr,e⟩ :=
      isOfFinAddOrder_iff_zsmul_eq_zero.mp (isOfFinAddOrder_of_finite x.2)
    exact ⟨r,hr,Prod.ext (by simp [h]) e⟩

private lemma standard_rank (n : ℕ) (T : Type) [AddCommGroup T] [Fintype T] :
    finrank ℤ ((Fin n → ℤ) × T) = n := by
  let f := LinearMap.fst ℤ (Fin n → ℤ) T
  have s : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  have k : finrank ℤ (LinearMap.ker f) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    intro x
    have h := (standard_torsion n x.val).mpr x.property
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero] at h
    obtain ⟨r,hr,e⟩ := h
    exact ⟨r,hr,Subtype.ext e⟩
  rw [← (LinearMap.ker f).finrank_quotient_add_finrank, k,
    (f.quotKerEquivOfSurjective s).finrank_eq, add_zero, Module.finrank_pi,
    Fintype.card_fin]

lemma int_gens :
    Can (ALL (M : Type) [AddCommGroup M] [ERep M], data ℤ M ⟶ₑ abGens M) := by
  eff_intro' M +_
  eff_obtain l hl : getE (⊤ : Submodule ℤ M)
  · eff
  eff_use l
  · eff
  · apply top_unique
    let A := AddSubgroup.closure {x | x ∈ l}
    change (⊤ : Submodule ℤ M) ≤ AddSubgroup.toIntSubmodule A
    rw [← hl]
    exact Submodule.span_le.mpr AddSubgroup.subset_closure

lemma standard_ab :
    Can (TGROUP T, INPUT n, abData ((Fin n → ℤ) × T)) := by
  classical
  eff_intro' T n
  eff_obtain l hl : listAll T
  · eff
  let := Fintype.ofList l hl
  unfold abData
  rw [standard_rank]
  eff_have : listAll (AddCommGroup.torsion ((Fin n → ℤ) × T))
  · eff_apply can_listAll_surj T _ (fun t => ⟨(0,t),(standard_torsion n _).mpr rfl⟩)
    · exact fun x => ⟨x.val.2,Subtype.ext
        (Prod.ext ((standard_torsion n _).mp x.property).symm rfl)⟩
    · eff
    · eff
  eff [int_gens, standard_data]

abbrev Index := ℕ × (Σ m : ℕ, Fin m → {n : ℕ // n ≠ 0})
abbrev FinPart (i : Index) := (j : Fin i.2.1) → ZMod (i.2.2 j).val
abbrev Standard (i : Index) := (Fin i.1 → ℤ) × FinPart i

private lemma exists_standard (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    ∃ i, Nonempty (Standard i ≃ₗ[ℤ] M) := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n,ι,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  let z := Fintype.equivFin ι
  let A i := ZMod (p i ^ e i)
  let g := f.trans (Finsupp.addEquivFunOnFinite.prodCongr
    ((DirectSum.addEquivProd A).trans (LinearEquiv.piCongrLeft' ℤ A z).toAddEquiv))
  exact ⟨(n, ⟨_, fun j => ⟨p (z.symm j) ^ e (z.symm j),
    pow_ne_zero _ (hp _).ne_zero⟩⟩), ⟨g.symm.toIntLinearEquiv⟩⟩

private lemma standard_alg :
    Can (INPUT i, data ℤ (Standard i) ∧ₑ abData (Standard i)) := by
  eff_intro i
  let (j : Fin i.2.1) : NeZero (i.2.2 j).val := ⟨(i.2.2 j).property⟩
  eff [standard_data, standard_ab]

/-- Classification: compute data for the finitely generated abelian group. -/
lemma over_int : Can (PM ℤ M, abData M) := by
  eff_intro M _ modM _ h
  obtain rfl : modM = AddCommGroup.toIntModule M := Subsingleton.elim ..
  have := finite ℤ M h.can
  eff_obtain p := search ℤ M Index Standard (exists_standard M)
  · eff
  · eff
  · eff [standard_alg]
  eff_apply abData.of_equiv _ _ p.2.toAddEquiv
  · eff
  · eff [standard_alg]

end OAI.NumberTheory.Transcendence.Effective.FP
