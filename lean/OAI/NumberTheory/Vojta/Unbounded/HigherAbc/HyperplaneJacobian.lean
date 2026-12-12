module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.CoordinateIndices
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Explicit Jacobians on the sum hyperplane

Coordinates x (of length m+1) are the tail after normalizing the first
coordinate to 1. Omit tail entry k for chart k.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open Module OAI.NumberTheory.Vojta.Geometry Ultrafield Filter OAI.NumberTheory.Transcendence.Arith

variable {m : ℕ} {K : Type} [Field K]

@[expose] public def tailJac (x : Fin (m + 1) → K) (k : Fin (m + 1)) : K :=
  (x k / ∏ j, x j) * if k = Fin.last m then 1 else -1

private lemma tailJac_ne {x : Fin (m + 1) → K} (hne : ∀ j, x j ≠ 0) (k) :
    tailJac x k ≠ 0 := by
  unfold tailJac
  refine mul_ne_zero (div_ne_zero (hne _) (Finset.prod_ne_zero_iff.mpr (fun j _ => hne j))) ?_
  split <;> simp

open OAI.NumberTheory.Transcendence.Fields KaehlerDifferential in
private lemma tailJac_formula [CharZero K] {x : Fin (m + 1) → K}
    (htb : IsTranscendenceBasis ℚ (x ∘ Fin.castSucc))
    (hsum : ∑ j, x j = -1) (hne : ∀ j, x j ≠ 0)
    (k : Fin (m + 1)) :
    tailJac x k = (kaehlerBasis htb).det (fun j => dlog ℚ (x (skip k j))) := by
  let v j := D ℚ K (x j)
  have s : ∑ j, v j = 0 := by
    dsimp only [v]
    rw [← map_sum, hsum, map_neg, Derivation.map_one_eq_zero, neg_zero]
  have b : v ∘ Fin.castSucc = ⇑(kaehlerBasis htb) :=
    funext (fun j => (kaehlerBasis_apply htb j).symm)
  have r : x k / ∏ j, x j = (∏ j, x (skip k j))⁻¹ := by
    rw [← prod_skip x k, div_mul_eq_div_div_swap, div_self (hne k), one_div]
  change _ = (kaehlerBasis htb).det (fun j => (x (skip k j))⁻¹ • (v ∘ skip k) j)
  unfold tailJac
  rw [r, (kaehlerBasis htb).det.map_smul_univ (fun j => (x (skip k j))⁻¹) (v ∘ skip k),
    alt_skip _ _ s, b, Basis.det_self, Finset.prod_inv_distrib, smul_eq_mul]

variable {ι : Type} {u : Ultrafilter ι} {E : ι → Type} [∀ i, Field (E i)]

private lemma isEval (φ : K →+* Ultrafield u E) :
    ArithmeticJacobian.IsEval u (fun z => (φ z).rep) where
  zero := mk_eq_zero.mp (by rw [mk_rep, map_zero])
  one := (mk_eq_mk (y := 1)).mp (by rw [mk_rep, map_one, map_one])
  add x y := (mk_eq_mk (y := (φ x).rep + (φ y).rep)).mp (by simp)
  mul x y := (mk_eq_mk (y := (φ x).rep * (φ y).rep)).mp (by simp)

private lemma map_tailJac
    (φ : K →+* Ultrafield u E)
    {x : Fin (m + 1) → K} {a : ∀ i, Fin (m + 1) → E i}
    (hx : ∀ j, φ (x j) = mk (fun i => a i j))
    (k) :
    φ (tailJac x k) = mk (fun i => tailJac (a i) k) := by
  let z j i := a i j
  let s : ∀ i, E i := if k = Fin.last m then 1 else -1
  have h : (fun i => tailJac (a i) k) = (z k / ∏ j, z j) * s := by
    funext i
    simp only [tailJac, Pi.mul_apply, Pi.div_apply, Finset.prod_apply, z, s]
    split <;> rfl
  rw [h, map_mul, mk_div, map_prod, tailJac, map_mul, map_div₀, map_prod]
  simp only [hx, z, s]
  split <;> simp

@[expose] public def score {E : Type} [Field E] [NumberField E]
    (a : Fin (m + 1) → E) (sel : Place E → Fin (m + 1)) : ℝ :=
  ∑ᶠ v : Place E, v.weight *
    (Real.log (v.abv (tailJac a (sel v))) - ArithmeticJacobian.penalty v (a ∘ skip (sel v)))

variable [CharZero K] [Algebra.EssFiniteType ℚ K] [∀ i, NumberField (E i)]

open OAI.NumberTheory.Transcendence.Fields in
public lemma score_bound (jt : RelativeJacobianBound)
    {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, Algebra (F i) (E i)]
    (hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (hlim : Tendsto H u atTop) (hcheap : NegligibleFieldCost u H F)
    {x : Fin (m + 1) → K} (htb : IsTranscendenceBasis ℚ (x ∘ Fin.castSucc))
    (hsum : ∑ j, x j = -1) (hne : ∀ j, x j ≠ 0)
    (φ : K →+* Ultrafield u E)
    (a : ∀ i, Fin (m + 1) → E i)
    (hx : ∀ j, φ (x j) = mk (fun i => a i j))
    (hht : ∀ z, ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ sel, score (a i) sel ≤ charge (F i) (E i) + ε * H i := by
  have ax : ∀ᶠ i in u, ∀ j, a i j = (φ (x j)).rep i :=
    eventually_all.mpr (fun j => mk_eq_iff.mp (hx j).symm)
  have aj : ∀ᶠ i in u, ∀ k, tailJac (a i) k = (φ (tailJac x k)).rep i :=
    eventually_all.mpr (fun k => mk_eq_iff.mp (map_tailJac φ hx k).symm)
  have bound := jt (isEval φ) hdeg hlim hcheap hht (kaehlerBasis htb)
    (fun k j => x (skip k j)) (fun _ _ => hne _) (tailJac x)
    (tailJac_formula htb hsum hne) (tailJac_ne hne) hε
  filter_upwards [ax, aj, bound] with i ax aj hb sel
  simpa only [score, Function.comp_def, ← ax, ← aj] using hb sel

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
