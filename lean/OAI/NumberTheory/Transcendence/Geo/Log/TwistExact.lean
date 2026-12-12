module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Geo.Katz.Jet
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import OAI.NumberTheory.Transcendence.Geo.Log.Contract
import OAI.NumberTheory.Transcendence.Deep.CDGA.Graded
import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange

/-!
# Twisted acyclicity along a log divisor

Twist the log de Rham complex by a closed one-form (`d - θ ∧`).
Modulo a thickening defined by a monomial in log generators, we
get acyclicity if at each generator the residue of `θ` is outside
`0, ..., m-1` in the residue field (`m` the exponent).

For a single reduced divisor, contract by the Euler vector field
dual to dlog of that generator. Then induct using
`TwistExactMod.prod_pow`. Applications: Gauss-Manin, log comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Module IsLocalRing

variable {A : Type*} [CommRing A] {P : Prelog A} {D : Diff P}

private structure Euler (D : Diff P) (t : P.M) (v : D.Omega →ₗ[A] A) : Prop where
  dx (x) : P.α t ∣ v (D.dx x)
  dlog (m) : P.α t ∣ v (D.dlog m) - multiplicity t m

variable {t : P.M} {v : D.Omega →ₗ[A] A}

private lemma dvd_mul {x y : D.Forms} {a : A} (h : D.of a ∣ y) :
    D.of a ∣ x*y := by
  obtain ⟨z,rfl⟩ := h
  rw [← mul_assoc, ← D.of_comm, mul_assoc]
  exact dvd_mul_right ..

private lemma dvd_Dx {x} (h : P.α t ∣ x) : D.of (P.α t) ∣ D.Dx x := by
  obtain ⟨_,rfl⟩ := h
  rw [Dx_mul, Dx_α]
  exact dvd_add (dvd_mul_right ..) (dvd_mul (dvd_mul_right ..))

private lemma Euler.lie (h : Euler D t v) (x) : D.of (P.α t) ∣ D.lieD v x := by
  induction x using D.forms_induction with
  | of a => rw [lieD_of]; exact map_dvd _ (h.dx a)
  | Dx a => rw [lieD_Dx]; exact dvd_Dx (h.dx a)
  | Dlog m =>
    rw [lieD_Dlog]
    have e := dvd_Dx (D := D) (h.dlog m)
    rwa [map_sub, ← ι_dx D (_ : ℕ), ← nsmul_one, map_nsmul, dx_one, smul_zero,
      map_zero, sub_zero] at e
  | add _ _ f g => rw [map_add]; exact dvd_add f g
  | mul _ _ f g => rw [lieD_mul]; exact dvd_add (dvd_mul_of_dvd_left f _) (dvd_mul g)

variable {θ : D.Omega}

local notation "d" => D.cdga.twist (D.ι θ)
local notation "z" => D.of (P.α t)

private lemma Euler.boundary (h : Euler D t v)
    (hd : D.cdga.d (D.ι θ) = 0) (hv : IsUnit (v θ))
    (x : D.Forms) (hx : z ∣ d ((v θ) • x)) :
    z ∣ (v θ) • x - d (-(D.contract v x)) := by
  have da : z ∣ D.Dx (v θ) := by
    simpa [lieD_apply, hd] using h.lie (D.ι θ)
  have hy : z ∣ v θ • d x := by
    rw [CDGA.twist_def, d_smul, mul_smul_comm, add_sub_assoc, ← smul_sub] at hx
    exact (dvd_add_right (dvd_mul_of_dvd_left da _)).mp hx
  have dx : z ∣ d x := by
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hv
    rw [← one_smul A (d x), ← ha, mul_smul, smul_def]
    exact dvd_mul hy
  have c : z ∣ D.contract v (d x) := by
    obtain ⟨_,e⟩ := dx
    rw [e, ← smul_def, map_smul, smul_def]
    exact dvd_mul_right ..
  convert dvd_sub (h.lie x) c using 1
  rw [lieD_apply, map_neg, CDGA.twist_def, CDGA.twist_def, map_sub, contract_ι_mul]
  abel

variable [Module.Free A D.Omega]

private lemma Euler.exact (h : Euler D t v) (r : IsRegular (P.α t))
    (hd : D.cdga.d (D.ι θ) = 0) (hv : IsUnit (v θ)) :
    D.cdga.TwistExactMod (D.ι θ) z where
  inj {j x} hx e := by
    have := D.piece_free (Module.Free.chooseBasis ..) j
    have : (⟨x,hx⟩ : D.cdga.Piece j) = 0 :=
      r.isSMulRegular (by ext; simpa [smul_def] using e)
    exact congrArg GA.Piece.val this
  exact {j x} hx := by
    obtain ⟨y,e⟩ := hv.smul_bijective.2 (⟨x,hx⟩ : D.cdga.Piece j)
    obtain rfl : v θ • y.val = x := congrArg GA.Piece.val e
    rintro ⟨_,_,eq⟩
    have hc := neg_mem (D.contract_mem v y.property)
    have g : D.cdga.Graded := GA.Exterior.isInternal
    obtain ⟨b,eb⟩ := h.boundary hd hv y ⟨_,eq⟩
    refine ⟨_, hc, _, g.proj_mem j b, ?_⟩
    have := CDGA.twist_mem (D.ι_mem θ) hc
    rw [sub_add_cancel] at this
    rw [← g.proj_mul_left (D.of_mem _), zero_add, ← eb, g.proj_of_mem (sub_mem hx this)]

variable {ι : Type*} {x : ι → P.M} (hp : P.IsLog)
    (hc : ∀ m, D.logConst m → IsUnit m)
    (hf : P.IsFreeChart x)

include hp hc hf in
private lemma exists_euler {i} (hn : ¬ IsUnit (P.α (x i))) :
    ∃ v, Euler D (x i) v := by
  let I := Ideal.span {P.α (x i)}
  let f := Ideal.Quotient.mk I
  have hzero (a : A) : f a = 0 ↔ P.α (x i) ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have L := hf.multiplicity_isDeriv hp hn D (fun m hm =>
    multiplicity_of_isUnit_right (hc m hm)) f
    ((hzero _).mpr dvd_rfl)
  let l : D.Omega →ₗ[A] A ⧸ I :=
    { L.lift with
      map_smul' := fun a y =>
        (L.lift.map_smulₛₗ a y).trans (Algebra.smul_def a _).symm }
  obtain ⟨v,ev⟩ := Module.projective_lifting_property
    (Ideal.Quotient.mkₐ A I).toLinearMap l Ideal.Quotient.mk_surjective
  have e (y) : f (v y) = L.lift y := DFunLike.congr_fun ev y
  refine ⟨v, ?_, ?_⟩
  · intro; rw [← hzero, e, L.lift_dx]
  · intro; rw [← hzero, map_sub, e, L.lift_dlog, map_natCast, sub_self]

include hp hc hf

public lemma twistExact_monomial [IsLocalRing A] [Fintype ι]
    (hr : ∀ i, IsRegular (P.α (x i))) (m : ι → ℕ)
    (hd : D.cdga.d (D.ι θ) = 0)
    (hs : ∀ i, ¬ IsUnit (P.α (x i)) → ∀ v : D.Omega →ₗ[A] A,
      (∀ y, residue A (v (D.dlog y)) = multiplicity (x i) y) →
      ∀ j < m i, residue A (v θ) ≠ j) :
    D.cdga.TwistExactMod (D.ι θ) (D.of (∏ i, P.α (x i) ^ m i)) := by
  rw [← coe_base, map_prod]
  simp only [map_pow]
  refine .prod_pow _ (fun i => D.Dlog (x i)) _
    (fun _ => D.Dlog_mem _) (fun _ => D.d_Dlog _) (fun _ =>
      (D.d_of _).trans (D.Dx_α _)) (D.ι_mem _) hd ?_
  intro g _ i hi
  by_cases hn : IsUnit (P.α (x i))
  · exact .of_unit (hn.map _) _
  obtain ⟨v,hv⟩ := exists_euler hp hc hf hn
  have val (y) : residue A (v (D.dlog y)) = multiplicity (x i) y := by
    rw [← map_natCast (residue A), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact Ideal.mem_of_dvd _ (hv.dlog y) hn
  have e :
      D.ι (θ - ∑ j, g j • D.dlog (x j)) = D.ι θ - ∑ j, g j • D.Dlog (x j) := by
    simp
  rw [← e]
  apply hv.exact (hr i)
  · rw [e]
    simp [hd, -nsmul_eq_mul]
  · by_contra k
    classical
    apply hs i hn v val (g i) hi
    simpa [val, hf.multiplicity_gen hp hn, sub_eq_zero] using
      (residue_eq_zero_iff _).mpr k

end OAI.NumberTheory.Transcendence.Diff
