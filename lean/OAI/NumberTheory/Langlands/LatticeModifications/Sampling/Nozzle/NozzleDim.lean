module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
import OAI.NumberTheory.Langlands.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Coheight cap when all but one nozzle coordinate are constant -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle

open Langlands
open Langlands.AG Space Wall _root_.CategoryTheory Order Polynomial

variable {G : Ground} {ι : Type} {A : G.Alg} {f : ι → A}
         (N : Nozzle f)

lemma strict_box : StrictMono (PrimeSpectrum.comap N.map.toRingHom) := by
  intro p q h
  refine lt_of_le_not_ge (fun x hx => h.le hx) fun e => h.not_ge ?_
  intro y hy
  obtain ⟨m,n,c,k⟩ := N.powers y
  have a : N.map c ∈ q.asIdeal := by
    rw [←k]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hy _ (by have := (Fact.out : Nat.Prime G.p).pos; positivity))
  have b : N.map c ∈ p.asIdeal := @e c a
  rw [←k] at b
  rcases p.isPrime.mem_or_mem b with d|d
  · exact p.isPrime.mem_of_pow_mem _ d
  exact (p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ d (N.unit.pow _))).elim

include N

lemma coheight_proj (p : PrimeSpectrum A) : coheight p ≤
    coheight (PrimeSpectrum.comap (MvPolynomial.aeval (R := G.k) f).toRingHom p) := by
  refine (coheight_le_coheight_apply_of_strictMono _ N.strict_box p).trans ?_
  rw [← (RingHom.finite_iff_isIntegral_and_finiteType.mp N.finite).1.coheight_comap]
  have e : N.map.comp N.g = MvPolynomial.aeval f := AlgHom.ext N.over
  rw [←e]; exact le_rfl

lemma coheight_one (i : ι) {B : G.Alg} [IsDomain B] (x : A ⟶ B)
    (h : ∀ j, j ≠ i → ∃ c, x (f j) = algebraMap G.k _ c) :
    coheight (primeMap x ⊥) ≤ 1 := by
  classical
  let w j := if hj : j ≠ i then C ((h j hj).choose) else X
  let g := aeval (R := G.k) (x (f i))
  let a := MvPolynomial.aeval (R := G.k) w
  have e : x.hom.comp (MvPolynomial.aeval f) = g.comp a := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [g,a,AlgHom.comp_apply,MvPolynomial.aeval_X,w]
    split
    · rename_i hj; rw [aeval_C]; exact (h _ hj).choose_spec
    · rename_i hj; rw [aeval_X,not_not.mp hj]
  have r : Function.Surjective a := by
    have b : a.comp (aeval (MvPolynomial.X i)) = AlgHom.id _ _ :=
      Polynomial.algHom_ext (by simp [a,w])
    exact fun z => ⟨_,DFunLike.congr_fun b z⟩
  refine (N.coheight_proj _).trans ?_
  change coheight (PrimeSpectrum.comap (x.hom.comp (MvPolynomial.aeval f)).toRingHom ⊥) ≤ _
  rw [e]
  change coheight (PrimeSpectrum.comap a.toRingHom (PrimeSpectrum.comap g.toRingHom ⊥)) ≤ _
  rw [(RingHom.isIntegral_of_surjective a.toRingHom r).coheight_comap]
  rw [← WithBot.coe_le_coe]
  refine (coheight_le_krullDim _).trans ?_
  change ringKrullDim _ ≤ _
  simp [Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
