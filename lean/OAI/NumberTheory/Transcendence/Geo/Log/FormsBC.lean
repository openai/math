module

public import OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
import OAI.NumberTheory.Transcendence.Deep.CDGA.Graded
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Base change for the exterior algebra of forms

The hypothesis `OmegaBC` (base change of one-forms) implies base change
for all forms and for their individual pieces, over arbitrary rings.
This follows from the general case of the exterior algebra, for which we
construct an inverse to the base change map by a generator assignment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace IsBC

variable {R S M M' N N' : Type*}
  [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module S N] [AddCommMonoid N'] [Module S N']

lemma retract {σ : R →+* S} {f : M → N} (hf : IsBC σ f) (g : M' →ₛₗ[σ] N')
    (i : M' →ₗ[R] M) (p : M →ₗ[R] M') (j : N' →ₗ[S] N) (q : N →ₗ[S] N')
    (l : Function.LeftInverse p i) (r : Function.LeftInverse q j)
    (up : ∀ x, f (i x) = j (g x)) (dn : ∀ x, q (f x) = g (p x)) :
    IsBC σ g := by
  apply of_lift_unique
  intro P _ _ v
  obtain ⟨w, hw⟩ := hf.exists_lift (v.comp p)
  refine ⟨w.comp j, fun x => ?_, fun k hk => ?_⟩
  · rw [LinearMap.comp_apply, ← up, hw, LinearMap.comp_apply, l]
  · have : k.comp q = w := hf.ext (fun x => by
      rw [LinearMap.comp_apply, dn, hk (p x), hw, LinearMap.comp_apply])
    refine LinearMap.ext fun x => ?_
    rw [← this, LinearMap.comp_apply, LinearMap.comp_apply, r]

lemma also_of_span {σ : R →+* S} {f : M → N} (hf : IsBC σ f)
    (g : M →ₛₗ[σ] N') (k : N' →ₗ[S] N) (e : ∀ x, k (g x) = f x)
    (spanning : Submodule.span S (Set.range g) = ⊤) :
    IsBC σ g := by
  apply of_lift_unique
  intro P _ _ v
  obtain ⟨w,hw⟩ := hf.exists_lift v
  refine ⟨w.comp k, fun x => by rw [LinearMap.comp_apply, e, hw], fun z hz => ?_⟩
  refine LinearMap.ext fun x => ?_
  have h : x ∈ Submodule.span S (Set.range g) := spanning.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨y,rfl⟩ := hx; rw [hz y, LinearMap.comp_apply, e, hw]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | smul _ _ _ h => rw [map_smul, map_smul, h]

end IsBC

namespace GA.Exterior

variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S}

lemma map_spans (f : M →ₛₗ[σ] N)
    (h : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span S (Set.range (map f).f) = ⊤ := by
  let L := Submodule.span S (Set.range (map f).f)
  have mul : L * L ≤ L := by
    unfold L
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩
    exact ⟨x*y, map_mul ..⟩
  refine top_unique fun x hx => ?_
  clear hx
  induction x using induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact L.smul_mem _ (Submodule.subset_span ⟨1,map_one _⟩)
  | ι n =>
    have hn : n ∈ Submodule.span S (Set.range f) := h.symm ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem _ hn =>
      obtain ⟨m,rfl⟩ := hn
      exact Submodule.subset_span ⟨_, map_ι ..⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul]; exact L.smul_mem _ h
  | add _ _ h k => exact add_mem h k
  | mul _ _ h k => exact mul (Submodule.mul_mem_mul h k)

lemma extend (f : M →ₛₗ[σ] N) (hf : IsBC σ f)
    {A : Type*} [Ring A] [Algebra S A] (g : Exterior R M →+* A)
    (hg : ∀ r, g (algebraMap R _ r) = algebraMap S _ (σ r)) :
    ∃ e : Exterior S N →ₐ[S] A, ∀ x, e ((map f).f x) = g x := by
  let j : M →ₛₗ[σ] A :=
    { toFun m := g (ι R m)
      map_add' := by simp
      map_smul' r m := by rw [ι_smul, map_mul, hg, Algebra.smul_def] }
  obtain ⟨k,hk'⟩ := hf.exists_lift j
  have hk (m) : k (f m) = g (ι R m) := hk' m
  have anti (m n : N) : k m * k n = -(k n * k m) := by
    induction m using hf.induction with
    | add _ _ h l => rw [map_add, add_mul, h, l, mul_add]; simp [add_comm]
    | smul s m =>
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg]
      congr 1
      induction n using hf.induction with
      | add _ _ h l => rw [map_add, mul_add, h, l, add_mul]; simp [add_comm]
      | smul t n =>
        rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, hk, hk, ← map_mul,
          ← map_mul g]
        have eq : ι R m * ι R n = -(ι R n * ι R m) :=
          eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
        rw [eq,map_neg]
  have sq (n : N) : k n * k n = 0 := by
    induction n using hf.induction with
    | add m n hm hn =>
      rw [map_add, add_mul, mul_add, hm, mul_add, hn, anti m]; simp
    | smul s m =>
      have e : ι R m * ι R m = 0 := ExteriorAlgebra.ι_sq_zero _
      rw [map_smul, smul_mul_assoc, mul_smul_comm, hk, ← map_mul, e]
      simp
  let e : Exterior S N →ₐ[S] A := ExteriorAlgebra.lift S ⟨k,sq⟩
  refine ⟨e, fun x => ?_⟩
  induction x using induction with
  | algebraMap => rw [map_algebraMap, e.commutes, hg]
  | ι m => rw [map_ι]; exact (ExteriorAlgebra.lift_ι_apply S k sq _).trans (hk m)
  | add _ _ h l => rw [map_add, map_add, h, l, map_add]
  | mul _ _ h l => rw [map_mul, map_mul, h, l, map_mul]

private def mapLinear (f : M →ₛₗ[σ] N) : Exterior R M →ₛₗ[σ] Exterior S N where
  __ := (map f).f.toAddMonoidHom
  map_smul' := map_f_smul f

lemma map_isBC (f : M →ₛₗ[σ] N) (hf : IsBC σ f) :
    IsBC σ (map f).f := by
  let := σ.toAlgebra
  let g := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := (Exterior R M).carrier)
  obtain ⟨e,he⟩ := extend f hf g.toRingHom (fun r => (g.commutes r).trans
    (IsScalarTower.algebraMap_apply R S _ r))
  exact (IsBC.tensor R S (Exterior R M)).also_of_span (mapLinear f) e.toLinearMap he
    (map_spans f hf.span_range)

private lemma graded_aux : (Exterior R M).Graded := isInternal

private def inclAux (i : ℤ) : (Exterior R M).Piece i →ₗ[R] Exterior R M where
  __ := (Exterior R M).incl i
  map_smul' _ _ := rfl

private def projAux (i : ℤ) : Exterior R M →ₗ[R] (Exterior R M).Piece i where
  toFun x := ⟨_, graded_aux.proj_mem i x⟩
  map_add' _ _ := Piece.ext (map_add (graded_aux.proj i) ..)
  map_smul' r x := Piece.ext (by
    simpa only [base_smul, coe_smul, RingHom.id_apply] using graded_aux.proj_smul (base R M r) i x)

lemma component_isBC (f : M →ₛₗ[σ] N) (hf : IsBC σ f) (i : ℤ) :
    IsBC σ (component f i) := by
  refine (map_isBC f hf).retract _ (inclAux i) (projAux i) (inclAux i) (projAux i)
    (fun x => Piece.ext (graded_aux.proj_coe x)) (fun x => Piece.ext (graded_aux.proj_coe x))
    (fun _ => rfl) (fun x => ?_)
  exact Piece.ext ((map f).map_proj graded_aux graded_aux i x).symm

end GA.Exterior

namespace Diff

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
  {f : A →+* B} {D : Diff P} {E : Diff Q} {φ : P.Hom Q f}

lemma OmegaBC.forms (h : D.OmegaBC E φ) : IsBC f h.allows.map.f :=
  GA.Exterior.map_isBC h.allows.omegaMap h.bc

lemma OmegaBC.piece (h : D.OmegaBC E φ) (i : ℤ) : IsBC f (h.allows.pieceMap i) :=
  GA.Exterior.component_isBC h.allows.omegaMap h.bc i

end Diff

end OAI.NumberTheory.Transcendence
