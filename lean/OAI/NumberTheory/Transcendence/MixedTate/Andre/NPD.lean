module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPol

/-! # Poincaré duality over Q -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open Module

attribute [local instance] finiteQ

variable [Kit] {X Y Z : SP} {i j k l : ℤ}

def tr (X : SP) : X.Trace := (trace_exists X).some

def pair (X : SP) (h : i + j = 2 * X.dim) : X.H ℚ i →ₗ[ℚ] X.H ℚ j →ₗ[ℚ] ℚ :=
  (cupH h).compr₂ (tr X).toLinearMap

lemma pair_apply (h : i + j = 2 * X.dim) (x : X.H ℚ i) (y : X.H ℚ j) :
    pair X h x y = tr X (cupH h x y) := rfl

lemma pair_swap (h : i + j = 2 * X.dim) (x : X.H ℚ i) (y : X.H ℚ j) :
    pair X h x y = Cx.sign (i*j) • pair X (by omega) y x := by
  rw [pair_apply, pair_apply, cupH_comm, map_zsmul]

lemma pair_inj (X : SP) (h : i + j = 2 * X.dim) : Injective (pair X h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact pdQ h (fun y => (tr X).injective (by rw [map_zero, ← pair_apply, hx]; rfl))

omit [Kit] in
lemma two_dual {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] [FiniteDimensional ℚ M] [FiniteDimensional ℚ N]
    {f : M →ₗ[ℚ] Dual ℚ N} {g : N →ₗ[ℚ] Dual ℚ M}
    (hf : Injective f) (hg : Injective g) : Bijective f := by
  refine ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hf⟩
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) ?_
  rw [Subspace.dual_finrank_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hg).trans_eq Subspace.dual_finrank_eq

def pd (X : SP) (h : i + j = 2 * X.dim) : X.H ℚ i ≃ₗ[ℚ] Dual ℚ (X.H ℚ j) :=
  LinearEquiv.ofBijective (pair X h) (two_dual (pair_inj X h) (pair_inj X (by omega)))

lemma pair_ext (h : i + j = 2 * X.dim) {x y : X.H ℚ i}
    (e : ∀ z, pair X h x z = pair X h y z) : x = y :=
  pair_inj X h (LinearMap.ext e)

lemma pair_zero (h : i + j = 2 * X.dim) {x : X.H ℚ i}
    (e : ∀ z, pair X h x z = 0) : x = 0 :=
  pair_ext h (fun z => by rw [e, map_zero]; rfl)

/-- Cohomological pushforward, with our choice of trace normalizations. -/
def pf (f : X.alg ⟶ Y.alg) (e : i - 2 * X.dim = j - 2 * Y.dim) :
    X.H ℚ i →ₗ[ℚ] Y.H ℚ j :=
  (pd Y (j := 2 * (Y.dim : ℤ) - j) (by omega)).symm.toLinearMap ∘ₗ
    (pb f).dualMap ∘ₗ pair X (by omega)

lemma pf_pair (f : X.alg ⟶ Y.alg) (e : i - 2 * X.dim = j - 2 * Y.dim)
    (h : j + k = 2 * Y.dim) (x : X.H ℚ i) (y : Y.H ℚ k) :
    pair Y h (pf f e x) y = pair X (by omega) x (pb f y) := by
  obtain rfl : k = 2 * (Y.dim : ℤ) - j := by omega
  change pd Y h ((pd Y h).symm _) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma pair_pf (f : X.alg ⟶ Y.alg) (e : i - 2 * X.dim = j - 2 * Y.dim)
    (h : k + j = 2 * Y.dim) (x : X.H ℚ i) (y : Y.H ℚ k) :
    pair Y h y (pf f e x) = pair X (by omega) (pb f y) x := by
  rw [pair_swap, pf_pair,
    pair_swap (x := pb f y), Cx.sign_eq_of_even (j := k*i)]
  rw [← mul_sub]
  exact (show Even (j-i) by rw [Int.even_iff]; omega).mul_left k

lemma pair_assoc (a : i + j = l) {m : ℤ} (b : j + k = m) (h : l + k = 2 * X.dim)
    (x : X.H ℚ i) (y : X.H ℚ j) (z : X.H ℚ k) :
    pair X h (cupH a x y) z = pair X (by omega) x (cupH b y z) :=
  congrArg (tr X) (cupH_assoc a b h x y z)

lemma pair_even_assoc (hi : Even i) (a : i + j = l) {m : ℤ} (b : i + k = m)
    (h : l + k = 2 * X.dim) (x : X.H ℚ i) (y : X.H ℚ j) (z : X.H ℚ k) :
    pair X h (cupH a x y) z = pair X (by omega) y (cupH b x z) :=
  congrArg (tr X) (even_assoc hi a b h x y z)

lemma projection (f : X.alg ⟶ Y.alg) (e : i - 2 * X.dim = j - 2 * Y.dim)
    {m : ℤ} (a : j + k = l) (b : i + k = m)
    (x : X.H ℚ i) (y : Y.H ℚ k) :
    cupH a (pf f e x) y = pf f (by omega) (cupH b x (pb f y)) := by
  refine pair_ext (j := 2 * (Y.dim : ℤ) - l) (by omega) (fun z => ?_)
  rw [pair_assoc _ rfl, pf_pair, pf_pair, pb_cup, pair_assoc b rfl]

lemma pf_id (x : X.H ℚ i) : pf (𝟙 X.alg) rfl x = x := by
  refine pair_ext (j := 2 * (X.dim : ℤ) - i) (by omega) (fun z => ?_)
  rw [pf_pair, pb_id]

lemma pf_pf (f : X.alg ⟶ Y.alg) (g : Y.alg ⟶ Z.alg)
    (e : i - 2 * X.dim = j - 2 * Y.dim) (e' : j - 2 * Y.dim = k - 2 * Z.dim)
    (x : X.H ℚ i) :
    pf g e' (pf f e x) = pf (f ≫ g) (e.trans e') x := by
  refine pair_ext (j := 2 * (Z.dim : ℤ) - k) (by omega) (fun z => ?_)
  rw [pf_pair, pf_pair, pf_pair, pb_comp]

omit [Kit] in
lemma trace_scale (t t' : X.Trace) : ∃ a : ℚ, a ≠ 0 ∧ ∀ z, t z = a * t' z := by
  refine ⟨t (t'.symm 1), (map_ne_zero_iff _ t.injective).mpr
    ((map_ne_zero_iff _ t'.symm.injective).mpr one_ne_zero), fun z => ?_⟩
  obtain ⟨z,rfl⟩ := t'.symm.surjective z
  rw [LinearEquiv.apply_symm_apply, mul_comm _ z, ← smul_eq_mul z,
    ← map_smul, ← map_smul, smul_eq_mul, mul_one]

lemma pf_isPush (f : X.alg ⟶ Y.alg) (e : i - 2 * X.dim = j - 2 * Y.dim)
    (x : X.H ℚ i) : IsPush f x (pf f e x) :=
  ⟨e, tr X, tr Y, pf_pair f e _ x⟩

lemma exists_of_push {f : X.alg ⟶ Y.alg} {x : X.H ℚ i} {y : Y.H ℚ j} (h : IsPush f x y) :
    ∃ (e : i - 2 * X.dim = j - 2 * Y.dim) (a : ℚ), y = a • pf f e x := by
  obtain ⟨e,t,u,h⟩ := h
  obtain ⟨a,_,ha⟩ := trace_scale (tr Y) u
  obtain ⟨b,_,hb⟩ := trace_scale t (tr X)
  refine ⟨e, a*b, pair_ext (j := 2 * (Y.dim : ℤ) - j) (by omega) (fun z => ?_)⟩
  rw [map_smul, LinearMap.smul_apply, pf_pair, pair_apply, ha, h z, hb, ← mul_assoc]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
