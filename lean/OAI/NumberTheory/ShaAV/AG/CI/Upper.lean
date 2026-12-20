module

public import OAI.NumberTheory.ShaAV.AG.CI.Theory
import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.Taylor.Weight

/-!
# Upper Hilbert bound from interpolation

For large fixed `M`, to span forms of degree `M+n*d`, multiply monomials
in the cutting equations by separator forms. There is a correction term:
for monomials of exact degree `n` use all forms of degree `M`.
-/

namespace SAV.CI

open Module

variable {X : PV} {g M d : ℕ} {f : Fin g → X → ℂ}
  (hM : ∀ k, Interp X d f (M+k*d))

/-- Equation monomial. -/
private noncomputable def mon (f : Fin g → X → ℂ) (a : Fin g →₀ ℕ) : X → ℂ :=
  ∏ i, f i ^ a i

private lemma mon_step (a : Fin g →₀ ℕ) (j : Fin g) :
    mon f (Finsupp.single j 1 + a) = f j * mon f a := by
  simp only [mon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply]
  simp

open Classical in
private lemma interp_le {m : ℕ} (h : Interp X d f m)
    {s : zeros f → X → ℂ} (hs : ∀ x, s x ∈ X.forms m)
    (he : ∀ x y : zeros f, s x y = if y = x then 1 else 0)
    (P : Submodule ℂ (X → ℂ))
    (hsep : ∀ x, s x ∈ P)
    (hmul : ∀ i q, q ∈ X.forms (m-d) → q * f i ∈ P) :
    X.forms m ≤ P := by
  letI := h.finite.fintype
  intro v hv
  let u := ∑ x : zeros f, v x • s x
  have hu : u ∈ X.forms m :=
    Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hs x)
  have hup : u ∈ P := P.sum_mem fun x _ => P.smul_mem _ (hsep x)
  suffices v - u ∈ P from (P.sub_mem_iff_left hup).mp this
  have heq (y : zeros f) : u y = v y := by simp [u, Finset.sum_apply, he]
  refine Submodule.span_le.mpr ?_ (h.kernel (Submodule.sub_mem _ hv hu)
    (fun y hy => sub_eq_zero.mpr (heq ⟨y,hy⟩).symm))
  rintro _ ⟨i, q, hq, rfl⟩
  exact hmul i q hq

include hM

open Classical in
private lemma forms_le (n : ℕ) {s : ℕ → zeros f → X → ℂ}
    (hs : ∀ k x, s k x ∈ X.forms (M+k*d))
    (he : ∀ k (x y : zeros f), s k x y = if y = x then 1 else 0)
    {ι : Type*} (b : Basis ι ℂ (X.forms M))
    (P : Submodule ℂ (X → ℂ))
    (hsep : ∀ a : Fin g →₀ ℕ, a.degree ≤ n →
      ∀ x, s (n-a.degree) x * mon f a ∈ P)
    (hbase : ∀ a : Fin g →₀ ℕ, a.degree = n →
      ∀ j, (b j).val * mon f a ∈ P) :
    X.forms (M+n*d) ≤ P := by
  suffices ∀ k (a : Fin g →₀ ℕ), k + a.degree = n →
      X.forms (M+k*d) ≤ P.comap (LinearMap.mulRight ℂ (mon f a)) by
    intro v hv
    have h : v * mon f 0 ∈ P := this n 0 (by simp) hv
    simpa [mon] using h
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [zero_mul, add_zero, ← Submodule.map_subtype_top (X.forms M),
      Submodule.map_le_iff_le_comap, ← b.span_eq, Submodule.span_le, Set.range_subset_iff]
    exact hbase a (by omega)
  | succ k ih =>
    intro a ha
    refine interp_le (hM _) (hs _) (he _) _ ?_ ?_
    · have h := hsep a (by omega)
      rwa [show n-a.degree = k+1 by omega] at h
    intro i q hq
    rw [Nat.succ_mul, ← add_assoc, Nat.add_sub_cancel] at hq
    change q * f i * mon f a ∈ P
    rw [mul_assoc, ← mon_step]
    exact ih _ (by rw [map_add, Finsupp.degree_single, ← add_assoc, ha]) hq

public lemma upper (n : ℕ) :
    finrank ℂ (X.forms (M+n*d)) ≤
      (zeros f).ncard * (n+g).choose g +
      finrank ℂ (X.forms M) * g.multichoose n := by
  classical
  choose s hs he using fun k (x : zeros f) =>
    (hM k).surj (fun y => if y = x then 1 else 0)
  let b := Module.finBasis ℂ (X.forms M)
  let I := {a : Fin g →₀ ℕ // a.degree ≤ n}
  let J := {a : Fin g →₀ ℕ // a.degree = n}
  let K := Fin (finrank ℂ (X.forms M))
  let w : (zeros f × I) ⊕ (K × J) → X → ℂ := Sum.elim
    (fun (x,a) => s (n-a.val.degree) x * mon f a.val)
    (fun (j,a) => (b j).val * mon f a.val)
  have hw : X.forms (M+n*d) ≤ Submodule.span ℂ (Set.range w) :=
    forms_le hM n hs he b _
      (fun a ha x => Submodule.subset_span ⟨Sum.inl (x,⟨a,ha⟩), rfl⟩)
      (fun a ha j => Submodule.subset_span ⟨Sum.inr (j,⟨a,ha⟩), rfl⟩)
  haveI : Finite I := Finsupp.finite_of_degree_le n
  haveI : Finite J := Finsupp.finite_of_degree_eq n
  haveI : Finite (zeros f) := (hM n).finite
  have := Module.Finite.span_of_finite ℂ (Set.finite_range w)
  letI := Fintype.ofFinite ((zeros f × I) ⊕ (K × J))
  have h := (Submodule.finrank_mono hw).trans (finrank_range_le_card w)
  rwa [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Taylor.card_degree_le, Taylor.card_degree_eq, Nat.card_fin] at h

end SAV.CI
