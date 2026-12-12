module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Sheets

import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Continuation and height along the chart

A polynomial in a,b,d⁻¹ that vanishes for a dense set of a and all b
above a vanishes on chart points over any extension. To allow nonsimple
roots we take a power before reducing modulo the monic equation.
Apply this to continue split-power vanishing.

We also bound heights after evaluating on such a chart.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Sheets Dual Polynomial
namespace Chart

variable (C : Chart) {L : Type} [Field L]

local notation "Base" => MvPolynomial (Fin C.base) qbar
abbrev Loc := Localization.Away C.d
local notation "inc" => algebraMap Base (Loc C)
local notation "IdQ" => RingHom.id qbar

section
variable (σ : qbar →+* L) (a : Fin C.base → L) (hd : MvPolynomial.eval₂ σ a C.d ≠ 0)

def spec (hd : MvPolynomial.eval₂ σ a C.d ≠ 0) : C.Loc →+* L :=
  IsLocalization.Away.lift C.d (g := MvPolynomial.eval₂Hom σ a) (isUnit_iff_ne_zero.mpr hd)

lemma spec_inc (p : Base) : C.spec σ a hd (inc p) = MvPolynomial.eval₂ σ a p :=
  IsLocalization.Away.lift_eq ..

lemma spec_inv : C.spec σ a hd (IsLocalization.Away.invSelf C.d) =
    (MvPolynomial.eval₂ σ a C.d)⁻¹ := by
  have h := congrArg (C.spec σ a hd) (IsLocalization.Away.mul_invSelf C.d)
  rw [_root_.map_mul, spec_inc, _root_.map_one] at h
  exact eq_inv_of_mul_eq_one_right h

lemma spec_fiber : (C.F.map inc).map (C.spec σ a hd) = C.fiber σ a := by
  have he : (C.spec σ a hd).comp inc = MvPolynomial.eval₂Hom σ a :=
    RingHom.ext (C.spec_inc σ a hd)
  rw [Polynomial.map_map, he]
  rfl

end

variable {S : Set (Fin C.base → qbar)}
    (hS : Sheets.Dense S) (hd : ∀ a ∈ S, MvPolynomial.eval a C.d ≠ 0)


include hS in
lemma loc_zero (z : C.Loc)
    (h : ∀ a (ha : a ∈ S), C.spec IdQ a (hd a ha) z = 0) : z = 0 := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj C.d z
  have hz : p = 0 := by
    apply hS
    intro a ha
    change MvPolynomial.eval₂ IdQ a p = 0
    rw [← C.spec_inc IdQ a (hd a ha), ← hp, _root_.map_mul, h a ha, zero_mul]
  rw [hz, _root_.map_zero] at hp
  exact ((IsLocalization.Away.algebraMap_isUnit C.d).pow n).mul_left_eq_zero.mp hp

lemma root_dvd {f p : Polynomial qbar} (hf : f.Monic)
    (h : ∀ b, f.IsRoot b → p.IsRoot b) :
    f ∣ p ^ f.natDegree := by
  have hs := IsAlgClosed.splits f
  have hv := Multiset.prod_dvd_prod_of_dvd (fun x => X - Polynomial.C x) (fun _ => p)
    (S := f.roots) (fun x hx => dvd_iff_isRoot.mpr (h x ((mem_roots hf.ne_zero).mp hx)))
  rw [← hs.eq_prod_roots_of_monic hf, Multiset.map_const', Multiset.prod_replicate,
    splits_iff_card_roots.mp hs] at hv
  exact hv

include hS in
lemma continuation (p : Polynomial C.Loc)
    (h : ∀ a (ha : a ∈ S) b, (C.fiber IdQ a).IsRoot b →
      eval₂RingHom (C.spec IdQ a (hd a ha)) b p = 0)
    (σ : qbar →+* L) (a : Fin C.base → L) (b : L) (hab : C.Point σ a b) :
    eval₂RingHom (C.spec σ a hab.2) b p = 0 := by
  have hm := C.monic.map inc
  have dvd : C.F.map inc ∣ p ^ C.F.natDegree := by
    rw [← modByMonic_eq_zero_iff_dvd hm]
    ext i
    rw [coeff_zero]
    apply C.loc_zero hS hd
    intro x hx
    erw [← coeff_map, map_modByMonic _ hm, spec_fiber, Polynomial.map_pow]
    have monic : (C.fiber IdQ x).Monic := C.monic.map _
    suffices C.fiber IdQ x ∣ (p.map (C.spec IdQ x (hd x hx))) ^ C.F.natDegree by
      rw [(modByMonic_eq_zero_iff_dvd monic).mpr this, coeff_zero]
    rw [show C.F.natDegree = (C.fiber IdQ x).natDegree from (C.monic.natDegree_map _).symm]
    apply root_dvd monic
    intro y hy
    rw [IsRoot, eval_map]
    exact h x hx y hy
  have hzero : eval₂RingHom (C.spec σ a hab.2) b (C.F.map inc) = 0 := by
    rw [coe_eval₂RingHom, ← eval_map, spec_fiber]
    exact hab.1
  have hdiv := _root_.map_dvd (eval₂RingHom (C.spec σ a hab.2) b) dvd
  rw [hzero, zero_dvd_iff, _root_.map_pow] at hdiv
  exact (pow_eq_zero_iff'.mp hdiv).1


def scalar : qbar →+* Polynomial C.Loc :=
  Polynomial.C.comp ((inc).comp MvPolynomial.C)

def arg : Fin C.base ⊕ Fin 2 → Polynomial C.Loc :=
  Sum.elim (fun i => Polynomial.C (inc (MvPolynomial.X i)))
    ![X, Polynomial.C (IsLocalization.Away.invSelf C.d)]

def coord (i : Fin C.n) : Polynomial C.Loc :=
  MvPolynomial.eval₂ C.scalar C.arg (C.coords i)

variable {I : Type} (G : I → MvPolynomial (Fin C.n) qbar)

def universal (i : I) : Polynomial C.Loc :=
  MvPolynomial.eval₂ C.scalar C.coord (G i)

section
variable (σ : qbar →+* L) (a : Fin C.base → L) (b : L)
    (ha : MvPolynomial.eval₂ σ a C.d ≠ 0)

lemma eval_scalar :
    (eval₂RingHom (C.spec σ a ha) b).comp C.scalar = σ := by
  apply RingHom.ext
  intro x
  simp [scalar, spec_inc]

lemma eval_arg : eval₂RingHom (C.spec σ a ha) b ∘ C.arg = C.inputs σ a b := by
  funext j
  rcases j with i | i
  · simp [arg, inputs, spec_inc]
  · fin_cases i <;> simp [arg, inputs, spec_inv]

lemma eval_coord : eval₂RingHom (C.spec σ a ha) b ∘ C.coord = C.values σ a b := by
  funext i
  rw [Function.comp_apply, coord, MvPolynomial.eval₂_comp_left, eval_scalar, eval_arg]
  rfl

lemma eval_universal :
    eval₂RingHom (C.spec σ a ha) b ∘ C.universal G = C.tensor σ a b G := by
  funext i
  rw [Function.comp_apply, universal, MvPolynomial.eval₂_comp_left, eval_scalar, eval_coord]
  rfl

end

variable [Finite I] {k : ℕ} {f : (Fin k → I) → ℤ} {θ : ℝ}

include hS hd in
public lemma continue_dot
    (h : ∀ a ∈ S, ∀ b, (C.fiber IdQ a).IsRoot b →
      ∀ v, (∀ i, IsOfFinOrder (v i)) → PairVanishes f θ (C.tensor IdQ a b G) v)
    (σ : qbar →+* L) (a : Fin C.base → L) (b : L) (hab : C.Point σ a b) (w : I → L) :
    PairVanishes f θ (C.tensor σ a b G) w := by
  let T := {w | PairVanishes f θ (C.tensor σ a b G) w}
  suffices hw : w ∈ zcl T from PairVanishes.of_zcl_right hw (fun _ hv => hv)
  rw [show w = MvPolynomial.eval₂Hom σ w ∘ MvPolynomial.X by funext i; simp]
  refine mem_zcl_of_map_grid σ MvPolynomial.X _ (fun _ => infinite_roots qbar) ?_ w
  intro v hv
  simp only [Function.comp_def, MvPolynomial.eval_X]
  change PairVanishes f θ (C.tensor σ a b G) (σ ∘ v)
  intro j hj
  have eval (K : Type) [Field K] (τ : qbar →+* K) (x : Fin C.base → K) (y : K) (hx) :
      eval₂RingHom (C.spec τ x hx) y (splitDot f j (C.universal G) (C.scalar ∘ v)) =
        splitDot f j (C.tensor τ x y G) (τ ∘ v) := by
    rw [map_splitDot, eval_universal, ← Function.comp_assoc, ← RingHom.coe_comp,
      eval_scalar]

  rw [← eval L σ a b hab.2]
  refine C.continuation hS hd _ ?_ σ a b hab
  intro x hx y hy
  erw [eval]
  exact h x hx y hy v hv j hj

end Chart
end OAI.NumberTheory.Transcendence.Exponential.Transfer

/-! ## Height along a chart -/
namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Arith Emb MvPolynomial Tensor Tensor.Flat
open scoped Classical

namespace Chart
local notation "IdQ" => RingHom.id qbar

variable {ι J : Type} [Finite ι]

lemma eval_height {P : ℝ} (hP : 0 ≤ P)
    {p : J → MvPolynomial ι qbar} (hf : (Set.range p).Finite)
    (hd : ∀ j, (p j).totalDegree ≤ P) (x : ι → qbar) :
    affineHeight (eval x ∘ p) ≤ Nat.card ι * P +
      (affineHeight (fun i : J × (ι →₀ ℕ) => coeff i.2 (p i.1)) + P * affineHeight x) := by
  have hx := Set.finite_range x
  have hc : (Set.range (fun i : J × (ι →₀ ℕ) => coeff i.2 (p i.1))).Finite := by
    apply (hf.biUnion fun q _ => finiteRange_mvCoeff q).subset
    rintro _ ⟨⟨j, m⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨p j, ⟨_, rfl⟩, m, rfl⟩
  apply ((budget_arch (by positivity)).add
    ((budget_logsAff hc).add ((budget_logsAff hx).mul hP))).aff
  intro v j
  rw [Function.comp_apply, eval_eq]
  refine v.abv_sum_le_of_card (card_support_exp (hd j)) fun m hm => ?_
  apply v.abv_mul_le (v.abv_le_exp_logsAff hc (j,m))
  refine (v.abv_prod_le fun i _ => v.abv_pow_le (v.abv_le_exp_logsAff hx i) (m i)).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (le_totalDegree hm)).trans (hd j)) (v.logsAff_nonneg hx))


lemma bounded_eval (p : J → MvPolynomial ι qbar) (hf : (Set.range p).Finite) (H : ℝ) :
    ∃ M, ∀ x, affineHeight x ≤ H → affineHeight (eval x ∘ p) ≤ M := by
  obtain ⟨N, hN⟩ := (hf.image MvPolynomial.totalDegree).bddAbove
  have hd (j) : ((p j).totalDegree : ℝ) ≤ N := by
    exact_mod_cast hN (Set.mem_image_of_mem _ (Set.mem_range_self j))
  exact ⟨_, fun x hx => (eval_height (by positivity) hf hd x).trans
    (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by positivity))))⟩

variable (C : Chart)

lemma bounded_inputs (H : ℝ) :
    ∃ M, ∀ a, affineHeight a ≤ H → ∀ b, (C.fiber IdQ a).IsRoot b →
      affineHeight (C.inputs IdQ a b) ≤ M := by
  obtain ⟨B, hB⟩ := bounded_eval C.F.coeff C.F.finite_range_coeff H
  obtain ⟨D, hD⟩ := bounded_eval (fun _ : Unit => C.d) (Set.finite_range _) H
  refine ⟨H + ((Real.log 2 + B) + D), ?_⟩
  intro a ha b hb
  have hy : height b ≤ Real.log 2 + B := by
    refine (height_root_le (C.monic.map _).ne_zero hb).trans
      (add_le_add le_rfl ((projectiveHeight_le_affineHeight _).trans ?_))
    have e : (C.fiber IdQ a).coeff = eval a ∘ C.F.coeff :=
      funext fun i => Polynomial.coeff_map _ _
    unfold fiber at e
    rw [e]
    exact hB a ha

  refine (affineHeight_sumElim_le (Set.finite_range a) (Set.finite_range _)).trans
    (add_le_add ha ((affineHeight_le_sum _).trans ?_))
  rw [Fin.sum_univ_two]
  refine add_le_add hy ?_
  change height (eval a C.d)⁻¹ ≤ D
  rw [height_inv]
  exact hD a ha

@[expose] public def HeightLaw (H M : ℝ) : Prop :=
  ∀ R δ X B g P Q A G, 0 ≤ P → Family C R δ X B g P Q A G →
    ∀ a, affineHeight a ≤ H → ∀ b, (C.fiber IdQ a).IsRoot b →
      affineHeight (C.tensor IdQ a b G) ≤ Q * B + P * M

public lemma height_law (H : ℝ) : ∃ M, 0 ≤ M ∧ C.HeightLaw H M := by
  obtain ⟨N, hN⟩ := C.bounded_inputs H
  obtain ⟨V, hV⟩ := bounded_eval C.coords (Set.finite_range _) N
  refine ⟨Nat.card (Fin C.n) + max V 0, by positivity, ?_⟩
  intro R δ X B g P Q A G hP hf a ha b hb
  have hv : affineHeight (C.values IdQ a b) ≤ V :=
    hV _ (hN a ha b hb)
  exact (eval_height hP (Set.finite_range G) hf.1 (C.values IdQ a b)).trans
    ((add_le_add le_rfl (add_le_add hf.2.1
      (mul_le_mul_of_nonneg_left (hv.trans (le_max_left ..)) hP))).trans_eq (by ring))

end Chart
end OAI.NumberTheory.Transcendence.Exponential.Transfer
