module

public import OAI.NumberTheory.ShaAV.Smooth.Tangent
public import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.NumberTheory.ShaAV.Polar.Motion
import OAI.NumberTheory.ShaAV.PV.Coord
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transversality at the generic parameter

For an affine family of sections given independently in each slot by a
basepoint-free linear system, differentiate the section equations using
the arbitrary motions of the parameters. This produces tangent vectors on
which the section differentials evaluate to arbitrary values.
-/

namespace SAV.Polar

noncomputable section

open MvPolynomial Module

@[expose] public section

/-- Finite tangent tests. -/
structure Equations (X : PV) where
  ι : Type
  [finite : Finite ι]
  f : ι → MvPolynomial X.ι ℂ
  degree : ι → ℕ
  hom : ∀ i, (f i).IsHomogeneous (degree i)
  van : ∀ i x, eval (X.coord x) (f i) = 0
  test : ∀ x j v, v ∈ X.tangent x j ↔
    v j = 0 ∧ ∀ i, dPol (f i) (X.coord x) v = 0

attribute [instance] Equations.finite

/-- A basepoint-free system plus fixed sections. -/
structure Family (X : PV) (S T : Type) (d : ℕ) where
  u : T → MvPolynomial X.ι ℂ
  f : S → MvPolynomial X.ι ℂ
  hu : ∀ i, (u i).IsHomogeneous d
  hf : ∀ j, (f j).IsHomogeneous d
  free : ∀ x, ∃ i, eval (X.coord x) (u i) ≠ 0

end

namespace Family

variable {X : PV} {S T : Type} {d : ℕ} (F : Family X S T d) [Fintype T]

@[expose] public section

/-- The sections at parameter `a`. -/
def P (a : S × T → ℂ) (j : S) : MvPolynomial X.ι ℂ :=
  F.f j + ∑ i, a (j, i) • F.u i

lemma hom (a : S × T → ℂ) (j : S) : (F.P a j).IsHomogeneous d := by
  let W := homogeneousSubmodule X.ι ℂ d
  exact W.add_mem (F.hf j) (W.sum_mem fun i _ => W.smul_mem _ (F.hu i))

lemma eval_P (a : S × T → ℂ) (j : S) (x) :
    eval x (F.P a j) = eval x (F.f j) + ∑ i, a (j, i) * eval x (F.u i) := by
  simp [P, smul_eq_C_mul]

lemma pderiv_P (a : S × T → ℂ) (j : S) (x) (k) :
    eval x (pderiv k (F.P a j)) =
      eval x (pderiv k (F.f j)) + ∑ i, a (j, i) * eval x (pderiv k (F.u i)) := by
  simp [P, smul_eq_C_mul]

def GoodAt (a : S × T → ℂ) (x : X) : Prop :=
  (∀ j, eval (X.coord x) (F.P a j) = 0) →
    ∃ i, X.coord x i ≠ 0 ∧
      ∀ v ∈ X.tangent x i,
        (∀ j, dPol (F.P a j) (X.coord x) v = 0) → v = 0

/-- Differential is injective in some affine chart at every zero. -/
def Good (a : S × T → ℂ) : Prop := ∀ x, F.GoodAt a x

end

lemma dPol_P (a : S × T → ℂ) (j : S) (x v) :
    dPol (F.P a j) x v =
      dPol (F.f j) x v + ∑ i, a (j, i) * dPol (F.u i) x v := by
  simp only [dPol_apply, pderiv_P, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm ..

/-- There is a good parameter when the number of slots equals the tangent dimension. -/
public theorem exists_good [Fintype S] (E : Equations X)
    (hd : ∀ x, finrank ℂ (X.tangent x (X.lead x)) = Fintype.card S) :
    ∃ a, F.Good a := by
  classical
  obtain ⟨t, ht, hchain⟩ := chain_of_kills_constants (Sum.elim E.f (Sum.elim F.f F.u))
  obtain ⟨a, ha⟩ := exists_parameters (S × T) ht.countable
  refine ⟨a, fun x hx => ⟨X.lead x, by simp, ?_⟩⟩
  let z := X.coord x
  let W := X.tangent x (X.lead x)
  let L : W →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun j => (dPol (F.P a j) z).comp W.subtype
  suffices h : Function.Surjective L by
    have he : finrank ℂ W = finrank ℂ (S → ℂ) := by simpa using hd x
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h
    exact fun v hv hv' => congrArg Subtype.val
      (hi (a₁ := ⟨v, hv⟩) (a₂ := 0) (by rw [map_zero]; exact funext hv'))
  intro y
  obtain ⟨i, hi⟩ := F.free x
  let b (k : S × T) := if k.2 = i then - y k.1 / eval z (F.u i) else 0
  obtain ⟨δ, hδ, hδa⟩ := ha b
  let v (k) := δ (z k)
  have hv : v ∈ W := by
    refine (E.test ..).mpr ⟨by simp [v, z], fun e => ?_⟩
    calc
      _ = δ (eval (X.coord x) (E.f e)) := (hchain δ hδ (.inl e) z).symm
      _ = 0 := by rw [E.van, map_zero]
  refine ⟨⟨v, hv⟩, funext fun j => ?_⟩
  change dPol (F.P a j) z v = _
  have hz : δ (eval z (F.P a j)) = 0 := (congrArg δ (hx j)).trans (map_zero δ)
  have hf : δ (eval z (F.f j)) = dPol (F.f j) z v :=
    hchain δ hδ (.inr (.inl j)) z
  have hu (l) : δ (eval z (F.u l)) = dPol (F.u l) z v :=
    hchain δ hδ (.inr (.inr l)) z
  simp only [eval_P, map_add, hf, map_sum, δ.leibniz, hu, hδa, smul_eq_mul,
    Finset.sum_add_distrib, ← add_assoc, ← dPol_P] at hz
  have : ∑ l, eval z (F.u l) * b (j, l) = - y j := by
    simp [b, z, mul_div_cancel₀ _ hi]
  exact sub_eq_zero.mp (by rwa [this, ← sub_eq_add_neg] at hz)

end Family
end
end SAV.Polar
