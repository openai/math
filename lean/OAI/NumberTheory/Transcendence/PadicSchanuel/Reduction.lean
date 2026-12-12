/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Eric Wieser, Yuyang Zhao
-/

module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Counterexample
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main

import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import OAI.NumberTheory.Transcendence.Arith.Local.Ax
import OAI.NumberTheory.Transcendence.Deep.RZ.Hensel
import OAI.NumberTheory.Transcendence.Shared.FieldJet
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import all OAI.NumberTheory.Transcendence.Schanuel.Ax.Tangents
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
namespace Reduction

open Sum NormedSpace PadicComplex OAI.NumberTheory.Transcendence.Schanuel

variable {p n : ℕ} [Fact p.Prime]

/-! ## The Ax-type step -/
section

open MvPolynomial

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]

/-- Discrepancy image map (the negative of the coordinate discrepancy). -/
abbrev Δ (x : Coord n → F) :=
  disc (x ∘ inl) (x ∘ inr)

lemma neg_delta (x : Coord n → F) (D : Derivation ℚ F F) :
    -delta x (D ∘ x) = Δ x D :=
  funext fun _ => neg_sub _ _

/-- The discrepancy image isn't everything, but adding any integral
direction would fill. -/
def IsPrimitiveDiscrepancy (x : Coord n → F) : Prop :=
  LinearMap.range (Δ x) ≠ ⊤ ∧
    ∀ m : Fin n → ℤ, m ≠ 0 →
      LinearMap.range (Δ x) ⊔ F ∙ (fun i => (m i : F)) = ⊤

lemma isPrimitiveDiscrepancy_comp_iff (x : Coord n → F) (f : F →+* E) :
    IsPrimitiveDiscrepancy (f ∘ x) ↔ IsPrimitiveDiscrepancy x := by
  refine and_congr (not_congr (Ax.disc_range_map_iff (x ∘ inl) (x ∘ inr) f)) ?_
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  simpa [Δ, Function.comp_def] using
    Ax.disc_cover_map_iff (x ∘ inl) (x ∘ inr) (fun _ : Unit => fun i => (m i : F)) f

omit [CharZero F] in
lemma exists_fractionRing_lift (x : Coord n → F) (I : Ideal (MvPolynomial (Coord n) ℤ))
    [I.IsPrime] (h : RingHom.ker (aeval x).toRingHom = I) :
    let R := MvPolynomial (Coord n) ℤ ⧸ I
    ∃ f : FractionRing R →+* F,
      f ∘ (fun i => algebraMap R _ (Ideal.Quotient.mk I (X i))) = x := by
  subst I
  intro R
  let a := (aeval (R := ℤ) x).toRingHom
  refine ⟨IsFractionRing.lift (K := FractionRing R) a.kerLift_injective, funext fun i => ?_⟩
  rw [Function.comp_apply, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
  exact aeval_X _ _

/-- Primitivity transfers along equality of the algebraic loci. -/
lemma IsPrimitiveDiscrepancy.transfer {x : Coord n → F} (h : IsPrimitiveDiscrepancy x) (t : Coord n → E)
    (ht : ∀ P : MvPolynomial (Coord n) ℤ, aeval t P = 0 ↔ aeval x P = 0) :
    IsPrimitiveDiscrepancy t := by
  let I := RingHom.ker (aeval (R := ℤ) x).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  let L := FractionRing (MvPolynomial (Coord n) ℤ ⧸ I)
  obtain ⟨f, hf⟩ := exists_fractionRing_lift x I rfl
  obtain ⟨g, hg⟩ := exists_fractionRing_lift t I (SetLike.ext fun P => ht P)
  have : CharZero L := f.charZero
  rw [← hg, isPrimitiveDiscrepancy_comp_iff (F := L) _ g, ← isPrimitiveDiscrepancy_comp_iff _ f, hf]
  exact h

variable {x : Coord n → F}

/-- If the plane is already inside the image, multiplicative coordinates don't move. -/
lemma IsPrimitiveDiscrepancy.derivation_eq_zero_of_discrepancy_mem_span (h : IsPrimitiveDiscrepancy x)
    (D : Derivation ℚ F F) {J : Type} (v : J → Fin n → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : Δ x D ∈ Submodule.span F (Set.range v))
    (hr : Submodule.span F (Set.range v) ≤ LinearMap.range (Δ x)) (i : Fin n) :
    D (x (.inl i)) = 0 := by
  by_contra hi
  obtain ⟨m, hmi, -, hm⟩ := Ax.integral_vector _ _ D v hc hd i hi
  exact h.1 (by
    apply top_unique
    rw [← h.2 m (fun e => hmi (congrFun e i))]
    rw [sup_eq_left.mpr hr] at hm
    exact sup_le le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr hm))

lemma IsPrimitiveDiscrepancy.derivation_comp_eq_zero (h : IsPrimitiveDiscrepancy x)
    (D : Derivation ℚ F F) (hd : Δ x D = 0) : D ∘ x = 0 := by
  have hy := h.derivation_eq_zero_of_discrepancy_mem_span D (fun _ : Unit => 0) (by simp)
    (by rw [hd]; exact zero_mem _) (by simp)
  funext j
  rcases j with i | i
  · exact hy i
  · simpa [Δ, disc_apply, hy] using congrFun hd i

open TrivSqZeroExt
open scoped DualNumber

lemma exists_derivation_of_subring_jet (S : Subring F[ε]) (h : ∀ j ∈ S, j.fst = 0 → j = 0) :
    ∃ D : Derivation ℚ F F, ∀ j ∈ S, D j.fst = j.snd := by
  obtain ⟨f, hf, hf'⟩ := FieldJet.exists_section_of_subring S h
  let D : Derivation ℚ F F := {
    toFun a := (f a).snd
    map_add' := by simp
    map_smul' := by simp [map_rat_smul]
    map_one_eq_zero' := by simp
    leibniz' a b := by
      change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
      simp [snd_mul, hf, mul_comm]
  }
  exact ⟨D, fun j hj => congrArg snd (hf' j hj)⟩

/-- Pass from polynomial tangent vectors to field derivations. -/
lemma exists_derivation_of_isTangent {v : Coord n → F} (hv : IsTangent x v) :
    ∃ D : Derivation ℚ F F, D ∘ x = v := by
  let j : Coord n → F[ε] := fun i => (x i, v i)
  let φ := eval₂Hom ((algebraMap F _).comp (algebraMap ℤ F)) j
  obtain ⟨D, h⟩ := exists_derivation_of_subring_jet φ.range (by
    rintro _ ⟨P, rfl⟩
    unfold φ j
    rw [Hensel.dual_taylor]
    exact fun h => TrivSqZeroExt.ext h (hv P h))
  exact ⟨D, funext fun i => h (j i) ⟨X i, by simp [φ]⟩⟩

lemma IsPrimitiveDiscrepancy.transverse (h : IsPrimitiveDiscrepancy x) : Transverse x where
  inj v hv hzero := by
    obtain ⟨D, rfl⟩ := exists_derivation_of_isTangent hv
    exact h.derivation_comp_eq_zero D (by rw [← neg_delta, hzero, neg_zero])
  miss D hi J _ r hr hd := by
    -- The kernel of r is spanned by D-constant vectors, by base change.
    let K := IntermediateField.adjoin ℚ {x | D x = 0}
    let r' : Matrix J (Fin n) K := Matrix.of fun j i =>
      ⟨_, IntermediateField.subset_adjoin _ _ (hr j i)⟩
    let U := LinearMap.ker r'.mulVecLin
    let v : U → Fin n → F := fun t i => ↑(t.val i)
    let H := Submodule.span F (Set.range v)
    have hH : H = LinearMap.ker (Matrix.of r).mulVecLin := by
      convert! Groups.vecSpan_ker K.val.toRingHom r' using 1
      rw [Groups.vecSpan_eq_span, Set.image_eq_range]
      rfl
    have hΔ : Δ x D ∈ H := by
      rw [← neg_delta, neg_mem_iff, hH]
      exact LinearMap.mem_ker.mpr (funext hd)
    have : ¬ H ≤ LinearMap.range (Δ x) := by
      intro le
      obtain ⟨i, hi⟩ := hi
      refine hi (h.derivation_eq_zero_of_discrepancy_mem_span D v (fun t j => ?_) hΔ le i)
      exact FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
        (isAlgebraic_algebraMap (R := K) (A := F) (t.val j)) (fun _ he => he)
    obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.mp this
    rw [hH, LinearMap.mem_ker] at hw
    refine ⟨w, congrFun hw, fun z hz he => hw' ?_⟩
    obtain ⟨E, rfl⟩ := exists_derivation_of_isTangent hz
    rw [← neg_mem_iff, ← he, neg_delta]
    exact ⟨_, rfl⟩

end

local notation "C" => ℂ_[p]

/-! ## Descent to algebraic elements over ℚp

For the packet coordinates `x`, put `d g := g • x - x` on the Galois group.
We will show `d = o(d)` as germs at 1, by duality. For any linear functional
`l` on scalar functions killing `o(d)`, a jet argument turns
`a ↦ l (fun g ↦ g • a - a)` into a derivation (retaining agreement
on those `a` varying at most like `d`). The derivation's discrepancy at `x` is
zero by differentiability of `exp`. Primitivity via Ax then forces
the derivation zero on `x`, so `l` kills each coordinate of `d`. -/
section

open Arith.Local Asymptotics Topology Filter
open scoped DualNumber

local notation "G" => GQp p

def galoisDifference : C →+ (G → C) where
  toFun a g := g • a - a
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_sub_add_comm]

lemma galoisDifference_apply (a : C) (g : G) : galoisDifference a g = g • a - a := rfl

lemma galoisDifference_one : galoisDifference (1 : C) = 0 := by
  ext; simp [galoisDifference_apply]

lemma galoisDifference_mul (a b : C) :
    galoisDifference (a * b) = a • galoisDifference b + b • galoisDifference a +
      galoisDifference a * galoisDifference b := by
  funext g
  simp only [galoisDifference_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, smul_mul']
  ring

lemma tendsto_galois_smul (a : C) : Tendsto (fun g : G => g • a) (𝓝 1) (𝓝 a) := by
  simpa using! (continuous_id.smul (continuous_const (y := a))).tendsto (1 : G)

lemma galoisDifference_exp_sub_isLittleO {a : C} (ha : ‖a‖ < expRadius p) :
    (galoisDifference (exp a) - exp a • galoisDifference a) =o[𝓝 1] galoisDifference a := by
  have hm := LogTheory.mem_exp_ball ha
  have hcomm (g : G) : g • exp a = exp (g • a) :=
    map_exp_of_mem_ball (MulSemiringAction.toRingHom G C g) (continuous_const_smul g) a hm
  exact ((hasFDerivAt_exp_of_mem_ball hm).isLittleO.comp_tendsto (tendsto_galois_smul a)).congr
    (fun g => by rw [Pi.sub_apply, galoisDifference_apply, hcomm]; rfl) (fun _ => rfl)

open TrivSqZeroExt in
/-- Modulo smaller differences, the orbit differences give a derivation on
the subring where they are of the right magnitude. Extend a scalar component to C. -/
lemma exists_derivation_of_galoisDifference (d : G → Coord n → C) (l : Module.Dual C (G → C))
    (hl : ∀ s, s =o[𝓝 1] d → l s = 0) :
    ∃ D : Derivation ℚ C C, ∀ a, galoisDifference a =O[𝓝 1] d → D a = l (galoisDifference a) := by
  let S : Subring C[ε] := {
    carrier := {a | galoisDifference a.fst =O[𝓝 1] d ∧ l (galoisDifference a.fst) = a.snd}
    zero_mem' := by
      rw [Set.mem_ofPred, fst_zero, map_zero, map_zero]
      exact ⟨isBigO_zero .., rfl⟩
    one_mem' := by
      rw [Set.mem_ofPred, fst_one, galoisDifference_one, map_zero]
      exact ⟨isBigO_zero .., rfl⟩
    neg_mem' := by
      rintro a ⟨ha, ha'⟩
      rw [Set.mem_ofPred, fst_neg, map_neg, map_neg, ha']
      exact ⟨ha.neg_left, rfl⟩
    add_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      rw [Set.mem_ofPred, fst_add, map_add, map_add, ha', hb']
      exact ⟨ha.add hb, rfl⟩
    mul_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      have cross : (galoisDifference a.fst * galoisDifference b.fst) =o[𝓝 1] d := by
        have ht : Tendsto (galoisDifference a.fst) (𝓝 1) (𝓝 0) := by
          simpa using! (tendsto_galois_smul a.fst).sub_const a.fst
        simpa only [one_smul] using! ((isLittleO_one_iff C).mpr ht).smul_isBigO hb
      rw [Set.mem_ofPred, fst_mul, galoisDifference_mul]
      refine ⟨((hb.const_smul_left _).add (ha.const_smul_left _)).add_isLittleO cross, ?_⟩
      rw [map_add, hl _ cross, add_zero, map_add, map_smul, map_smul, ha', hb',
        smul_eq_mul, smul_eq_mul, mul_comm b.fst]
      rfl
  }
  obtain ⟨D, h⟩ := exists_derivation_of_subring_jet S (by
    rintro j ⟨-, hj⟩ he
    rw [he, map_zero, map_zero] at hj
    exact TrivSqZeroExt.ext he hj.symm)
  exact ⟨D, fun a ha => h (a, l (galoisDifference a)) ⟨ha, rfl⟩⟩

/-- The Galois orbit is locally constant at 1. -/
lemma eventually_fixed_exponentialCoordinates {z : Fin n → C} (hs : ∀ i, ‖z i‖ < expRadius p)
    (h : IsPrimitiveDiscrepancy (exponentialCoordinates z)) :
    ∀ᶠ g : G in 𝓝 1, ∀ i, g • exponentialCoordinates z i = exponentialCoordinates z i := by
  let x := exponentialCoordinates z
  let d : G → Coord n → C := fun g i => galoisDifference (x i) g
  suffices d =o[𝓝 1] d by
    have : ∀ᶠ g in 𝓝 1, d g = 0 := by
      by_contra! hne
      exact isLittleO_irrefl hne this
    exact this.mono fun g hg i => sub_eq_zero.mp (congrFun hg i)
  have hx : ∀ i, galoisDifference (x i) =O[𝓝 1] d := isBigO_pi.mp (isBigO_refl d _)

  let V : Submodule C (G → C) := {
    carrier := {a | a =o[𝓝 1] d}
    zero_mem' := isLittleO_zero ..
    add_mem' := fun ha hb => IsLittleO.add ha hb
    smul_mem' := fun c _ ha => IsLittleO.const_smul_left ha c
  }
  refine isLittleO_pi.mpr fun j =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V (galoisDifference (x j))).mp ?_
  intro l hl
  have hl' : ∀ s, s =o[𝓝 1] d → l s = 0 := (Submodule.mem_dualAnnihilator l).mp hl
  obtain ⟨D, hD⟩ := exists_derivation_of_galoisDifference d l hl'
  rw [← hD _ (hx j)]
  refine congrFun (h.derivation_comp_eq_zero D ?_) j
  funext i
  have dz : galoisDifference (x (inr i)) = galoisDifference (z i) := by simp [x, galoisDifference_one]
  have hz : galoisDifference (z i) =O[𝓝 1] d := by rw [← dz]; exact hx _
  have he := hl' _ ((galoisDifference_exp_sub_isLittleO (hs i)).trans_isBigO hz)
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at he
  change D (x (inr i)) - D (x (inl i)) / exp (z i) = 0
  rw [hD _ (hx _), hD _ (hx _), dz, sub_eq_zero, eq_div_iff (exp_ne_zero (hs i)), mul_comm]
  exact he.symm

lemma isAlgebraic_exponentialCoordinates {z : Fin n → C} (hs : ∀ i, ‖z i‖ < expRadius p)
    (h : IsPrimitiveDiscrepancy (exponentialCoordinates z)) (i : Coord n) :
    IsAlgebraic ℚ_[p] (exponentialCoordinates z i) := by
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff ..).mp (eventually_fixed_exponentialCoordinates hs h)
  obtain ⟨y, hy⟩ := mem_of_fixed L (exponentialCoordinates z i) fun _ hg => hL hg i
  rw [← hy]
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom (IsScalarTower.toAlgHom ℚ_[p] L C)

end

/-! ## Rank of spans of discrepancies -/

/-- A rationally independent tuple with primitive discrepancy gives a counterexample.
The variation condition follows from p-adic logarithm independence. -/
lemma IsPrimitiveDiscrepancy.counterexample_of_linearIndependent {z : Fin n → C}
    (h : IsPrimitiveDiscrepancy (exponentialCoordinates z)) (hai : PadicLogarithms.Independence)
    (hs : ∀ i, ‖z i‖ < expRadius p) (hli : LinearIndependent ℚ z) :
    Counterexample p n z where
  small := hs
  norm_point := by
    rintro (i | i) <;> apply LogTheory.close_norm
    · rw [exponentialCoordinates_inl, LogTheory.norm_exp_sub_one (hs i)]
      exact (hs i).trans (expRadius_lt_one p)
    · rw [exponentialCoordinates_inr, add_sub_cancel_left]
      exact (hs i).trans (expRadius_lt_one p)
  alg i := by
    simpa using (isAlgebraic_exponentialCoordinates hs h (.inr i)).sub isAlgebraic_one
  alg_exp i := isAlgebraic_exponentialCoordinates hs h (.inl i)
  varies := by
    unfold Transcendental
    by_contra! halg
    have left : log ∘ (exp ∘ z) = z := funext fun i => log_exp (hs i)
    have ai := hai p _ (exp ∘ z) (fun i => exp_ne_zero (hs i)) halg (by rwa [left])
    rw [left] at ai
    apply h.1
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨D, hD⟩ := FieldDerivation.derivation_of_independent
      (ai.restrictScalars (algebraMap ℚ (PadicLogarithms.cpAlg p)).injective) w
    refine ⟨D, funext fun i => ?_⟩
    change D (1 + z i) - D (exp (z i)) / _ = w i
    rw [FieldDerivation.deriv_zero_of_isAlgebraic D (halg i), zero_div, sub_zero, map_add,
      D.map_one_eq_zero, zero_add, hD]
  transverse t ht := (h.transfer t (by
    rw [Subsingleton.elim (Ring.toIntAlgebra C) (inferInstance : Algebra ℤ C)]
    exact ht)).transverse

open KaehlerDifferential

def ExtendsDiscrepancyOnExpDisk (T : C →ₗ[ℚ] Ω[C⁄ℚ]) : Prop :=
  ∀ x : C, ‖x‖ < expRadius p → T x = discrepancy x

lemma discrepancy_add {x y : C} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    discrepancy (x + y) = discrepancy x + discrepancy y := by
  unfold discrepancy
  rw [LogTheory.exp_add hx hy, Derivation.leibniz, map_add, smul_add,
    smul_smul, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (exp_ne_zero hx), mul_one, mul_comm (exp y)⁻¹,
    mul_assoc, inv_mul_cancel₀ (exp_ne_zero hy), mul_one]
  abel

-- Extend from the additive subgroup of small elements.
lemma exists_discrepancyExtension : ∃ T : C →ₗ[ℚ] Ω[C⁄ℚ], ExtendsDiscrepancyOnExpDisk T := by
  let U : AddSubgroup C := {
    carrier := {x | ‖x‖ < expRadius p}
    add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
    zero_mem' := by simpa using expRadius_pos p
    neg_mem' := by simp
  }
  let : DivisibleBy Ω[C⁄ℚ] ℤ :=
    ⟨fun v n => (n : ℚ)⁻¹ • v, by simp, fun {n} v hn => by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ (Int.cast_ne_zero.mpr hn)]⟩
  obtain ⟨t, ht⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom
    U.subtype Subtype.val_injective
    (.mk' (discrepancy ∘ Subtype.val) fun x y => discrepancy_add x.prop y.prop)
  exact ⟨{ t with map_smul' := map_rat_smul t }, fun x hx => DFunLike.congr_fun ht ⟨x, hx⟩⟩

-- Use the scalar action from the ℚ-algebra (see Arith.Local.Basic).
open scoped Arith.Local

abbrev pairing (T : C →ₗ[ℚ] Ω[C⁄ℚ]) (l : Module.Dual C Ω[C⁄ℚ]) : C →ₗ[ℚ] C :=
  (l.restrictScalars ℚ).comp T

section
variable {T : ℂ_[p] →ₗ[ℚ] Ω[ℂ_[p]⁄ℚ]}

lemma ExtendsDiscrepancyOnExpDisk.mem_range (h : ExtendsDiscrepancyOnExpDisk T)
    {z : Fin n → C} (hs : ∀ i, ‖z i‖ < expRadius p) (w : Fin n → C) :
    w ∈ LinearMap.range (Δ (exponentialCoordinates z)) ↔ ∃ l, pairing T l ∘ z = w := by
  let e : Module.Dual C Ω[C⁄ℚ] ≃ₗ[C] Derivation ℚ C C :=
    linearMapEquivDerivation ℚ C
  rw [← neg_mem_iff, LinearMap.mem_range, e.surjective.exists]
  refine exists_congr fun l => ?_
  have : Δ (exponentialCoordinates z) (e l) = -(pairing T l ∘ z) := by
    funext i
    rw [Δ, disc_apply, Function.comp_apply, Function.comp_apply, exponentialCoordinates_inl,
      exponentialCoordinates_inr, map_add, (e l).map_one_eq_zero, zero_add]
    change _ = -l (T (z i))
    rw [h _ (hs i), discrepancy, map_sub, map_smul, neg_sub, smul_eq_mul, div_eq_inv_mul]
    rfl
  rw [this, neg_inj]

/-- Any ℚ-linear map can be interpolated on V by applying a linear functional to T. -/
def HasDiscrepancyInterpolation (T : C →ₗ[ℚ] Ω[C⁄ℚ]) (V : Submodule ℚ C) : Prop :=
  ∀ f : C →ₗ[ℚ] C, ∃ l, ∀ x ∈ V, pairing T l x = f x

/-- Restricting to a rational hyperplane gives the spanning property by induction. -/
lemma ExtendsDiscrepancyOnExpDisk.discrepancyRange_sup_eq_top (h : ExtendsDiscrepancyOnExpDisk T)
    {V : Submodule ℚ C} (ih : ∀ U, U < V → HasDiscrepancyInterpolation T U)
    (z : Fin n → C) (hs : ∀ i, ‖z i‖ < expRadius p)
    (hli : LinearIndependent ℚ z) (hz : ∀ i, z i ∈ V)
    (m : Fin n → ℤ) (hm : m ≠ 0) :
    LinearMap.range (Δ (exponentialCoordinates z)) ⊔ C ∙ (fun i => (m i : C)) = ⊤ := by
  obtain ⟨r, hr⟩ := Fields.exists_linearMap hli (fun i => (m i : ℚ))
  obtain ⟨t, htV, ht1⟩ : ∃ t ∈ V, r t = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! he
      exact hm (funext he)
    exact ⟨_, V.smul_mem (m j : ℚ)⁻¹ (hz j), by simp [hr, hj]⟩
  have good : HasDiscrepancyInterpolation T (V ⊓ LinearMap.ker r) :=
    ih _ (lt_of_le_not_ge inf_le_left (fun h => one_ne_zero <|
      ht1.symm.trans (LinearMap.mem_ker.mp ((h htV).2))))
  apply top_unique
  intro w _
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hli w
  obtain ⟨l, hl⟩ := good f
  apply Submodule.mem_sup.mpr
  refine ⟨_, (h.mem_range hs _).mpr ⟨l, rfl⟩,
    _, Submodule.mem_span_singleton.mpr ⟨f t - pairing T l t, rfl⟩, ?_⟩
  funext i
  have h := hl (z i - (m i : ℚ) • t)
    ⟨sub_mem (hz i) (V.smul_mem _ htV), LinearMap.mem_ker.mpr (by simp [hr, ht1])⟩
  rw [map_sub, map_sub, hf, map_smul, map_smul, Rat.smul_def, Rat.smul_def,
    Rat.cast_intCast] at h
  change pairing T l (z i) + (f t - pairing T l t) * m i = w i
  linear_combination h

/-- Every small basis of a minimal subspace where interpolation fails is a counterexample. -/
lemma ExtendsDiscrepancyOnExpDisk.counterexample_of_minimal_failure
    (h : ExtendsDiscrepancyOnExpDisk T) (hai : PadicLogarithms.Independence)
    {V : Submodule ℚ C} (ih : ∀ U, U < V → HasDiscrepancyInterpolation T U)
    (hv : ¬ HasDiscrepancyInterpolation T V)
    (b : Module.Basis (Fin n) ℚ V) :
    let z := V.subtype ∘ b
    (∀ i, ‖z i‖ < expRadius p) → Counterexample p n z := by
  intro z hs
  have hli : LinearIndependent ℚ z :=
    b.linearIndependent.map' V.subtype V.ker_subtype
  refine IsPrimitiveDiscrepancy.counterexample_of_linearIndependent
    ⟨?_, h.discrepancyRange_sup_eq_top ih z hs hli (fun i => (b i).2)⟩ hai hs hli
  intro full
  apply hv
  intro f
  obtain ⟨l, hl⟩ := (h.mem_range hs (f ∘ z)).mp (by rw [full]; exact Submodule.mem_top)
  have : (pairing T l).comp V.subtype = f.comp V.subtype := b.ext (congrFun hl)
  exact ⟨l, fun x hx => DFunLike.congr_fun this ⟨x, hx⟩⟩

open Filter Topology

lemma ExtendsDiscrepancyOnExpDisk.hasDiscrepancyInterpolation_of_finite
    (h : ExtendsDiscrepancyOnExpDisk T) (hai : PadicLogarithms.Independence)
    (refute : NoScaledCounterexample)
    (V : Submodule ℚ C) [Module.Finite ℚ V] :
    HasDiscrepancyInterpolation T V := by
  induction hn : Module.finrank ℚ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_contra hv
    have smaller (U) (hu : U < V) : HasDiscrepancyInterpolation T U := by
      have := Submodule.finiteDimensional_of_le hu.le
      exact ih _ ((Submodule.finrank_lt_finrank_of_lt hu).trans_eq hn) U rfl
    let b := Module.finBasis ℚ V
    let z (k : ℕ) (i) := (p : C) ^ k * (b i : C)
    have late : ∀ᶠ k in atTop, Counterexample p _ (z k) := by
      have small : ∀ᶠ k in atTop, ∀ i, ‖z k i‖ < expRadius p := by
        refine eventually_all.mpr fun i => ?_
        have : Tendsto (fun k => ‖z k i‖) atTop (𝓝 0) := by
          simpa [z] using ((LogTheory.tendsto_pow_p p C).mul_const (b i : C)).norm
        exact this.eventually (gt_mem_nhds (expRadius_pos p))
      filter_upwards [small] with k hk
      have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
      let u := Units.mk0 _ (pow_ne_zero k hp)
      have hz : V.subtype ∘ b.unitsSMul (fun _ => u) = z k := by
        funext i
        rw [Function.comp_apply, Module.Basis.unitsSMul_apply]
        change V.subtype ((p : ℚ) ^ k • b i) = _
        rw [map_smul, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast]
        rfl
      rw [← hz] at hk ⊢
      exact h.counterexample_of_minimal_failure hai smaller hv _ hk
    obtain ⟨k, hk⟩ := eventually_atTop.1 late
    apply refute p _ (z k)
    intro j
    simpa only [z, pow_add, mul_assoc] using hk (j + k) (Nat.le_add_left _ _)

lemma span_comp (T : C →ₗ[ℚ] Ω[C⁄ℚ]) {ι : Type} (z : ι → C) :
    Submodule.span C (Set.range (T ∘ z)) =
      Submodule.span C ((Submodule.span ℚ (Set.range z)).map T : Set Ω[C⁄ℚ]) := by
  rw [Submodule.map_span, Submodule.span_span_of_tower, Set.range_comp]

lemma ExtendsDiscrepancyOnExpDisk.finrank_discrepancy_eq_rationalRank
    (h : ExtendsDiscrepancyOnExpDisk T) (hai : PadicLogarithms.Independence)
    (refute : NoScaledCounterexample)
    (z : Fin n → C) (hs : ∀ i, ‖z i‖ < expRadius p) :
    Module.finrank C (Submodule.span C (Set.range (discrepancy ∘ z))) = rationalRank z := by
  let V := Submodule.span ℚ (Set.range z)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite _ (Set.finite_range z)
  let b := Module.finBasis ℚ V
  let v := V.subtype ∘ b
  have li : LinearIndependent C (T ∘ v) := by
    rw [Fields.li_iff_dual]
    intro y
    have li : LinearIndependent ℚ v :=
      b.linearIndependent.map' V.subtype V.ker_subtype
    obtain ⟨f, hf⟩ := Fields.exists_linearMap li y
    obtain ⟨l, hl⟩ := h.hasDiscrepancyInterpolation_of_finite hai refute V f
    exact ⟨l, fun i => (hl (v i) (b i).property).trans (hf i)⟩
  have eq : Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range z) := by
    change _ = V
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, V.map_subtype_top]
  have : T ∘ z = discrepancy ∘ z := funext fun i => h _ (hs i)
  rw [← this, span_comp, ← eq, ← span_comp, finrank_span_eq_card li, Fintype.card_fin]
  rfl

end

end Reduction

open PadicComplex NormedSpace
open scoped Arith.Local

public theorem Conjecture.of_noScaledCounterexample :
    PadicLogarithms.Independence → NoScaledCounterexample → Conjecture := by
  intro hai refute p hp n z hs
  obtain ⟨T, h⟩ := Reduction.exists_discrepancyExtension (p := p)
  have hr := h.finrank_discrepancy_eq_rationalRank hai refute z hs
  refine ⟨fun i => ⟨PadicComplex.hasSum_exp (hs i), exp_ne_zero (hs i)⟩, ?_, hr⟩

  -- The discrepancies lie in a span of dimension the transcendence degree.
  let W := Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))
  have : Module.Finite ℂ_[p] W := Module.Finite.span_of_finite _ (Set.finite_range _)
  rw [← hr, Module.finrank_eq_rank]
  refine le_trans ?_ (Fields.rank_dSpan ℚ (Set.range z ∪ Set.range (exp ∘ z))).le
  refine Submodule.rank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact sub_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Submodule.subset_span ⟨_, .inl ⟨i, rfl⟩, rfl⟩)

end OAI.NumberTheory.Transcendence.PadicSchanuel
