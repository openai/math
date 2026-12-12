module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Vanishing and finiteness on cell cohomology

The term of degree `n` in cohomology satisfies any Serre property if
each vertex `i` has the property in degree `n-A.deg i`. This follows
by the peel filtration.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Cell
open Cx

universe u
variable {C : Type*} [Category* C] (A : Cell C) {P : Cᵒᵖ ⥤ Cx.{u}} {n : ℤ}

/-! ### Termwise -/

lemma subsingleton_coh_E
    (h : ∀ i, Subsingleton ((P.obj (op (A.X i))).E (n - A.deg i))) :
    Subsingleton ((A.coh P).E n) :=
  ⟨fun _ _ => coh_ext' P fun i q e => by
    obtain rfl : q = n - A.deg i := by omega
    exact (h i).elim _ _⟩

lemma coh_isGE (h : ∀ i, (P.obj (op (A.X i))).IsGE (n - A.deg i)) : (A.coh P).IsGE n :=
  fun _ _ => A.subsingleton_coh_E fun i => h i _ (by omega)

lemma coh_isLE (h : ∀ i, (P.obj (op (A.X i))).IsLE (n - A.deg i)) : (A.coh P).IsLE n :=
  fun _ _ => A.subsingleton_coh_E fun i => h i _ (by omega)

lemma coh_boundedBelow (h : ∀ i, (P.obj (op (A.X i))).BoundedBelow) :
    (A.coh P).BoundedBelow := by
  choose b hb using h
  obtain ⟨k,hk⟩ := (Set.finite_range fun i => b i + A.deg i).bddBelow
  refine ⟨k, A.coh_isGE fun i j _ => hb i j ?_⟩
  have := hk (Set.mem_range_self i)
  omega

/-! ### Peel vertex -/

section
variable (i : A.ι) (hi : A.TopDegree i) (P)

def peelVertexIso : A.atom i ≅ (A.peel i hi).high :=
  @isoOne _ _ (A.peel i hi).high (A.subsingleton_tip i hi) (A.tip i hi) _ rfl

def peelHEquiv (n : ℤ) :
    (((A.peel i hi).high).coh P).H n ≃+
      (P.obj (op (A.X i))).H (n - A.deg i) :=
  (isoHEquiv (pullIso P (A.peelVertexIso i hi)) n).trans
    (A.atomHEquiv P i (by omega))

variable (R : Type*) [Ring R] [ScalarF R P]

lemma atomHEquiv_smul {k : ℤ} (h : A.deg i + k = n)
    (r : R) (x : ((A.atom i).coh P).H n) :
    A.atomHEquiv P i h (r • x) = r • A.atomHEquiv P i h x := by
  simp [atomHEquiv, (cohSingleIso_linear P R _).H_smul]

lemma peelHEquiv_smul (r : R) (x : (((A.peel i hi).high).coh P).H n) :
    A.peelHEquiv P i hi n (r • x) = r • A.peelHEquiv P i hi n x := by
  simp [peelHEquiv, (pull_linear P R _).H_smul, atomHEquiv_smul]

def peelHEquivLinear (n : ℤ) :
    (((A.peel i hi).high).coh P).H n ≃ₗ[R]
      (P.obj (op (A.X i))).H (n - A.deg i) :=
  { A.peelHEquiv P i hi n with
    map_smul' := peelHEquiv_smul A P i hi R }

@[simp] lemma peelHEquivLinear_apply (x : (((A.peel i hi).high).coh P).H n) :
    A.peelHEquivLinear P i hi R n x = A.peelHEquiv P i hi n x := rfl

end

/-- Devissage from vertices for any property closed under exact sequences. -/
lemma devissage_H (R : Type*) [Ring R] [ScalarF R P]
    (T : ∀ M : Type u, [AddCommGroup M] → [Module R M] → Prop)
    (zero : ∀ {M} [AddCommGroup M] [Module R M], Subsingleton M → T M)
    (step : ∀ {M N W} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]
        [Module R M] [Module R N] [Module R W]
        (f : M →ₗ[R] N) (g : N →ₗ[R] W), Function.Exact f g → T M → T W → T N)
    (h : ∀ i, T ((P.obj (op (A.X i))).H (n - A.deg i))) :
    T ((A.coh P).H n) := by
  induction A using peelInduction with
  | base A =>
    have := A.subsingleton_coh_E (P := P) (n := n) (fun i => isEmptyElim i)
    exact zero inferInstance
  | peel A i hi ih =>
    let c := A.peel i hi
    refine step (((pull P c.proj).HLinear (pull_linear P R _) n).comp
        (A.peelHEquivLinear P i hi R n).symm.toLinearMap)
      ((pull P c.incl).HLinear (pull_linear P R _) n) ?_ (h i) (ih fun j => h j.val)
    intro x
    change (pull P c.incl).H n x = 0 ↔ _
    rw [(c.shortExact P).exact_mid n x]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := (A.peelHEquivLinear P i hi R n).symm.surjective y
      exact ⟨z,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩

lemma vanish (h : ∀ i, Subsingleton ((P.obj (op (A.X i))).H (n - A.deg i))) :
    Subsingleton ((A.coh P).H n) := by
  let : ScalarF ℤ P := ScalarF.int _
  refine A.devissage_H ℤ (fun M _ _ => Subsingleton M) (fun v => v) ?_ h
  intro _ _ _ _ _ _ _ _ _ f g e
  exact zero_of_exact_zero (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) e

lemma acyclic (h : ∀ i, (P.obj (op (A.X i))).Acyclic) : (A.coh P).Acyclic :=
  fun _ => A.vanish fun i => h i _

lemma isNoetherian_H (R : Type*) [Ring R] [ScalarF R P]
    (h : ∀ i, IsNoetherian R ((P.obj (op (A.X i))).H (n - A.deg i))) :
    IsNoetherian R ((A.coh P).H n) := by
  refine A.devissage_H R (fun M _ _ => IsNoetherian R M) (fun _ => inferInstance) ?_ h
  intro _ _ _ _ _ _ _ _ _ f g e _ _
  exact isNoetherian_of_range_eq_ker f g e.linearMap_ker_eq.symm

lemma finite_H (R : Type*) [Ring R] [IsNoetherianRing R] [ScalarF R P]
    (h : ∀ i, Module.Finite R ((P.obj (op (A.X i))).H (n - A.deg i))) :
    Module.Finite R ((A.coh P).H n) := by
  have := A.isNoetherian_H (P := P) (n := n) R fun i => by have := h i; infer_instance
  infer_instance

lemma finite_support_H
    (h : ∀ i, {n | ¬ Subsingleton ((P.obj (op (A.X i))).H n)}.Finite) :
    {n | ¬ Subsingleton ((A.coh P).H n)}.Finite := by
  refine (Set.finite_iUnion fun i => (h i).image (· + A.deg i)).subset ?_
  intro n hn
  by_contra g
  exact hn (A.vanish (fun i => by
    by_contra k
    exact g (Set.mem_iUnion.mpr ⟨i, n - A.deg i, k, sub_add_cancel ..⟩)))

lemma atomHEquiv_nat {Q : Cᵒᵖ ⥤ Cx} (α : NatX P Q)
    (i : A.ι) {k : ℤ} (e : A.deg i + k = n)
    (x : ((A.atom i).coh P).H n) :
    A.atomHEquiv Q i e (((A.atom i).cohNat α).H n x) =
      (α.app _).H k (A.atomHEquiv P i e x) := by
  simp [atomHEquiv, HShift_nat, square_H_apply (cohSingleIso_nat P α (A.X i))]

lemma peelHEquiv_nat {Q : Cᵒᵖ ⥤ Cx} (α : NatX P Q)
    (i : A.ι) (hi : A.TopDegree i)
    (x : ((A.peel i hi).high.coh P).H n) :
    A.peelHEquiv Q i hi n (((A.peel i hi).high.cohNat α).H n x) =
      (α.app _).H _ (A.peelHEquiv P i hi n x) := by
  simp [peelHEquiv]
  rw [square_H_apply (cohNat_naturality ..), atomHEquiv_nat]

end OAI.NumberTheory.Transcendence.Cell
