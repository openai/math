module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
import Mathlib.FieldTheory.PerfectClosure

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


structure IsSegment {P : Prism R.k} {A : R.Alg}
    (i : P.R ⟶ A) (f g : A ⟶ P.R) (t : A) : Prop where
  idf : i ≫ f = 𝟙 _
  idg : i ≫ g = 𝟙 _
  z : f t = 0
  o : g t = 1
  unit (a : A) : IsUnit (f a) → IsUnit (g a) → IsUnit a

open Polynomial

private lemma raw (P : Prism R.k) :
    ∃ (A : R.Alg) (_ : IsDomain A) (i : P.R ⟶ A), ∃ f g t, IsSegment i f g t := by
  let u : P.K[X] →ₐ[P.K] P.K := aeval 0
  let v : P.K[X] →ₐ[P.K] P.K := aeval 1
  let M : Submonoid P.K[X] := {
    carrier := {x | IsUnit (u x) ∧ IsUnit (v x)}
    one_mem' := by simp
    mul_mem' := fun {x y} h k => ⟨by rw [map_mul]; exact h.1.mul k.1,
      by rw [map_mul]; exact h.2.mul k.2⟩ }
  let A := CommAlgCat.of R.k (Localization M)
  have sm : M ≤ nonZeroDivisors P.K[X] := fun a h =>
    mem_nonZeroDivisors_of_ne_zero (fun e => h.1.ne_zero (by rw [e,map_zero]))
  let f : Localization M →ₐ[P.K] P.K :=
    IsLocalization.liftAlgHom (f := u) (M := M) (fun y => y.property.1)
  let g : Localization M →ₐ[P.K] P.K :=
    IsLocalization.liftAlgHom (f := v) (M := M) (fun y => y.property.2)
  let i : P.R ⟶ A := CommAlgCat.ofHom (IsScalarTower.toAlgHom _ _ _)
  let j := algebraMap P.K[X] (Localization M)
  have e x : f (j x) = u x := IsLocalization.lift_eq _ _
  have e' x : g (j x) = v x := IsLocalization.lift_eq _ _

  refine ⟨A,IsLocalization.isDomain_of_le_nonZeroDivisors _ sm,i,
    CommAlgCat.ofHom (f.restrictScalars _),CommAlgCat.ofHom (g.restrictScalars _),
    j X,?_,?_,(e X).trans (aeval_X _), (e' X).trans (aeval_X _),?_⟩
  · ext x
    exact f.commutes x
  · ext x
    exact g.commutes x
  · change ∀ a, IsUnit (f a) → IsUnit (g a) → _
    intro a hf hg
    obtain ⟨⟨x,y⟩, h⟩ := IsLocalization.surj M a
    have hx : x ∈ M := by
      constructor
      · rw [←e x,← h,map_mul,e]; exact hf.mul y.property.1
      · rw [←e' x,← h,map_mul,e']; exact hg.mul y.property.2
    exact isUnit_of_mul_isUnit_left (h.symm ▸ IsLocalization.map_units _ (⟨x,hx⟩ : M))

private lemma perf_dom (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [IsDomain A] [CharP A p] :
    IsDomain (PerfectClosure A p) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NoZeroDivisors (PerfectClosure A p) := by
    constructor
    intro x y he
    obtain ⟨⟨m,x⟩,rfl⟩ := PerfectClosure.mk_surjective A p x
    obtain ⟨⟨n,y⟩,rfl⟩ := PerfectClosure.mk_surjective A p y
    simp only [PerfectClosure.zero_def, PerfectClosure.mk_mul_mk, PerfectClosure.eq_iff,
      iterate_frobenius] at he ⊢
    simpa [hp] using he
  exact NoZeroDivisors.to_isDomain _

lemma rainSegment (P : Prism R.k) :
    ∃ (A : R.Alg) (_ : IsDomain A) (_ : PerfectRing A R.p)
      (i : P.R ⟶ A), ∃ f g t, IsSegment i f g t := by
  obtain ⟨A,hA,i,f,g,t,h⟩ := raw P
  have := ZeroCast.charP A R.p
  have := CharP.of_ringHom_of_ne_zero (algebraMap R.k P.R) _ R.prime.out.ne_zero
  let r := PerfectClosure.of A R.p
  let := (r.comp (algebraMap R.k A)).toAlgebra
  let B := CommAlgCat.of R.k (PerfectClosure A R.p)
  let j : A ⟶ B := CommAlgCat.ofHom { r with commutes' := fun _ => rfl }
  let lift (w : A ⟶ P.R) : B ⟶ P.R :=
    CommAlgCat.ofHom { PerfectClosure.lift A R.p P.R w.hom.toRingHom with
      commutes' := fun x => w.hom.commutes x }
  have step (w : A ⟶ P.R) : j ≫ lift w = w := by ext; rfl
  refine ⟨B,perf_dom _ _,inferInstanceAs (PerfectRing (PerfectClosure A R.p) R.p),
    i ≫ j,lift f,lift g,j t,
    by rw [Category.assoc,step,h.idf],by rw [Category.assoc,step,h.idg],h.z,h.o,?_⟩
  intro x hx hy
  obtain ⟨⟨n,a⟩,he⟩ := PerfectClosure.mk_surjective A R.p x
  have eq : j a = x ^ (R.p^n) := by
    subst x
    exact (PerfectClosure.iterate_frobenius_mk A R.p n a).symm.trans
      (iterate_frobenius R.p n _)
  have hu : IsUnit a := h.unit a
    (show IsUnit ((lift f).hom (j a)) from by rw [eq,map_pow]; exact hx.pow _)
    (show IsUnit ((lift g).hom (j a)) from by rw [eq,map_pow]; exact hy.pow _)
  apply (isUnit_pow_iff (pow_ne_zero n R.prime.out.ne_zero)).mp
  exact eq ▸ hu.map j.hom

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
