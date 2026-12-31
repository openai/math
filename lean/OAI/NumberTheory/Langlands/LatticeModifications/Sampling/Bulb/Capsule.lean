module

import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Bin.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Envelope.Primitive

/-!
# Projection of a generically étale chart to a monic cover

One polynomial coordinate, separating over prescribed fibers,
with formulas recovering chart coordinates after inverting Δ.
A finite envelope tracks points outside the étale locus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Polynomial Bin Envelope Function

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k} {ρ : Type}

/-- Algebraic certificate of projection. -/
structure Capsule (a : A ⟶ B) (x : B ⟶ CommAlgCat.of k k)
    (s : Set (PrimeSpectrum A)) (t : A) (v : ρ → B) where
  χ : Polynomial A
  mon : χ.Monic
  Δ : A
  ne : Δ ≠ 0
  dvd : t ∣ Δ
  sep {K : Type} [Field K] (f : A →+* K) : f Δ ≠ 0 → (χ.map f).Separable
  project : box χ ⟶ B
  base : into χ ≫ project = a
  clear : Clears project ((into χ).hom Δ)
  center : x.hom (project.hom (seed χ)) = 0
  numer : ρ → Polynomial A
  formula (i : ρ) : project.hom (form χ (numer i)) = a.hom Δ * v i
  C : CommAlgCat.{0} k
  u : box χ ⟶ C
  finite : u.hom.toRingHom.Finite
  sepOver : Separates (into χ ≫ u).hom.toRingHom s (u.hom (seed χ))
  j : C ⟶ B
  factor : u ≫ j = project
  w : C
  localIso : Clears j w
  avoids : x.hom (j.hom w) ≠ 0

private lemma sep_test {χ : Polynomial A} (mon : χ.Monic)
    {K : Type} [Field K] (f : A →+* K) :
    (χ.map f).Separable ↔ f (χ.resultant (derivative χ)) ≠ 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
    (natDegree_map_le (p := derivative χ) (f := f))
  rw [Separable, derivative_map, ← isUnit_resultant_iff_isCoprime (mon.map f),
    ← resultant_map_map, ← mon.natDegree_map f, hr, resultant_add_right_deg _ _ _ _ _ le_rfl,
    (mon.map f).coeff_natDegree, one_pow, one_mul, isUnit_iff_ne_zero]

private lemma uniform
    [Algebra A B] [IsDomain A] [Algebra.FiniteType A B]
    (S : Subalgebra A B)
    (h : ∀ b : B, ∃ d : A, d ≠ 0 ∧ d • b ∈ S)
    {t : A} (ht : t ≠ 0) (v : ρ → B) [Finite ρ] :
    ∃ D : A, D ≠ 0 ∧ t ∣ D ∧ (∀ i, D • v i ∈ S) ∧
      ∀ b : B, ∃ n : ℕ, D ^ n • b ∈ S := by
  classical
  obtain ⟨g, hg⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose d ne mem using h
  let s := g ∪ (Set.finite_range v).toFinset
  let D := t * ∏ b ∈ s, d b
  have ok (b) (hb : b ∈ s) : D • b ∈ S := by
    obtain ⟨c, hc⟩ : d b ∣ D := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hb) _
    rw [hc, mul_comm, mul_smul]
    exact S.smul_mem (mem b) c
  refine ⟨D, mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun _ _ => ne _),
    dvd_mul_right .., fun i => ok _ (Finset.mem_union_right _ (by simp)), fun b => ?_⟩
  have hb : b ∈ Algebra.adjoin A (g : Set B) := by rw [hg]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    exact ⟨1, by rw [pow_one]; exact ok _ (Finset.mem_union_left _ hb)⟩
  | algebraMap x =>
    exact ⟨0, by rw [pow_zero, one_smul]; exact S.algebraMap_mem _⟩
  | add b c _ _ ib ic =>
    obtain ⟨m, hm⟩ := ib
    obtain ⟨n, hn⟩ := ic
    refine ⟨m+n, ?_⟩
    rw [pow_add, smul_add]
    apply S.add_mem
    · rw [mul_comm, mul_smul]
      exact S.smul_mem hm _
    · rw [mul_smul]
      exact S.smul_mem hn _
  | mul b c _ _ ib ic =>
    obtain ⟨m, hm⟩ := ib
    obtain ⟨n, hn⟩ := ic
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact S.mul_mem hm hn

lemma capsule [Infinite k] [IsDomain A] [IsIntegrallyClosed A]
    (a : A ⟶ B) (x : B ⟶ CommAlgCat.of k k)
    (fg : a.hom.toRingHom.FiniteType)
    (r : B) (inj : Injective (toAway r).hom)
    (et : (a ≫ toAway r).hom.toRingHom.Etale)
    (thin : ThinAt (Spec.map a) ((ptSpec B).symm (kernel x.hom.toRingHom)))
    {s : Set (PrimeSpectrum A)} (hs : s.Finite)
    {t : A} (ht : t ≠ 0) (v : ρ → B) [Finite ρ] :
    Nonempty (Capsule a x s t v) := by
  let := a.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType A B := fg
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ => (a.hom.commutes _).symm
  let K := FractionRing A
  obtain ⟨L, _, _, _, _, _, _, e, ie, C, fin, sp, w, cl, avoid⟩ := envelope K r inj et _ thin
  rw [(ptSpec B).apply_symm_apply] at avoid
  let C' := CommAlgCat.of k C
  let g := base A C'
  obtain ⟨h, van, sep⟩ := separate
    (show C →ₐ[k] k from (incl C ≫ x).hom)
    (hs.insert (kernel (algebraMap A K)))
  obtain ⟨⟨χ, mon, sepK, crit⟩, span⟩ := primitive ie sp (Set.mem_insert ..) sep
  let u : box χ ⟶ C' := unpack g h ((crit χ).mp dvd_rfl)
  have hu : into χ ≫ u = g := into_unpack ..
  have uh : u.hom (seed χ) = h := unpack_seed ..
  have finite : u.hom.toRingHom.Finite := by
    let := u.hom.toRingHom.toAlgebra
    have : IsScalarTower A (box χ) C' := .of_algebraMap_eq fun r =>
      congrArg (·.hom r) hu.symm
    exact Module.Finite.of_restrictScalars_finite A (box χ) C'
  have iu : Injective u.hom := by
    refine (injective_iff_map_eq_zero _).mpr fun b => ?_
    obtain ⟨q, rfl⟩ := onto χ b
    rw [map_form, hu, uh, form_zero, crit]
    exact id
  let f := u ≫ incl C
  have hf : into χ ≫ f = a := by
    rw [← Category.assoc, hu]
    rfl
  have fh : f.hom (seed χ) = (h : B) := congrArg (incl C).hom uh
  let d := χ.resultant (derivative χ)
  have dne : d ≠ 0 := fun e =>
    ((sep_test mon _).mp sepK) ((congrArg (algebraMap A K) e).trans (map_zero _))
  obtain ⟨D, ne, dvd, numer, span⟩ := uniform
    (aeval (h : B) : Polynomial A →ₐ[A] B).range span (mul_ne_zero ht dne) v
  choose N hN using fun i => (AlgHom.mem_range _).mp (numer i)
  refine ⟨⟨χ, mon, D, ne, (dvd_mul_right ..).trans dvd, ?_, f, hf, ⟨cl.inj.comp iu, ?_⟩,
    by rw [fh]; exact van, N, ?_, C', u, finite, ?_, incl C, rfl, w, cl, avoid⟩⟩
  · intro K _ b e
    exact (sep_test mon b).mpr
      (ne_zero_of_dvd_ne_zero e (map_dvd b ((dvd_mul_left ..).trans dvd)))
  · intro b
    obtain ⟨n, q, hq⟩ := span b
    refine ⟨form χ q, n, ?_⟩
    rw [map_form, hf, fh, show f.hom ((into χ).hom D) = algebraMap A B D from
      congrArg (·.hom D) hf,
      ← map_pow, ← Algebra.smul_def]
    exact hq
  · intro i
    rw [map_form, hf, fh]
    exact hN i
  · rw [hu, uh]
    exact fun b c mem => sep b c (Set.mem_insert_of_mem _ mem)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
