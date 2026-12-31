module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
import OAI.ArithmeticGeometry.Langlands.TiltedDeterminants
import OAI.NumberTheory.Langlands.ValuationFraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Price from a square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open Digit Rates Matrix _root_.WittVector
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (AinfC p) V]
  {r : ℕ}
  {C H C' H' : Submodule (AinfC p) V}
  {f : V →ₗ[AinfC p] V}
  {d : ℝ}

local notation "O" => unitBall (Tilt p (Cp p))
local notation "R" => AinfC p
local notation "c₀" => (WittVector.constantCoeff : R →+* O)

namespace Portico

variable (P : Portico C H C' H' f r d)
include P

lemma nonneg : 0 ≤ d := by
  obtain ⟨_, _, m, _, _, rfl⟩ := P.coords
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) m.det.property)

lemma left : C' ≤ C := by
  obtain ⟨a, _⟩ := P.coords
  exact a.le

lemma right : H ≤ H' := by
  obtain ⟨_, b, _⟩ := P.coords
  exact b.le

lemma contain : H ⊔ C.map f ≤ H' := by
  refine sup_le P.right ?_
  rintro _ ⟨x, hx, rfl⟩
  exact P.enter ⟨x, hx⟩

lemma meet : C' = C ⊓ H.comap f := by
  obtain ⟨a, b, m, e, hd, _⟩ := P.coords
  have h (x : C) : (x : V) ∈ C' ↔ f x ∈ H := by
    rw [← a.ker, ← b.ker ⟨_, P.enter x⟩, ← e]
    constructor
    · intro h; rw [h, mulVec_zero]
    · intro h
      have := congrArg m.adjugate.mulVec h
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
      exact (smul_eq_zero.mp this).resolve_left hd
  exact le_antisymm (fun x hx => ⟨a.le hx, (h ⟨x, a.le hx⟩).mp hx⟩)
    (fun x hx => (h ⟨x, hx.1⟩).mpr hx.2)

private lemma coords_mem (a : Gallery C C' r) (b : Gallery H' H r)
    (m : Matrix (Fin r) (Fin r) O)
    (hm : ∀ x : C, m.mulVec (a.map x) = b.map ⟨_, P.enter x⟩) (y : H') :
    (y : V) ∈ H ⊔ C.map f ↔ ∃ z, m.mulVec z = b.map y := by
  rw [Submodule.mem_sup]
  have eq (x : C) : m.mulVec (a.map x) = b.map y ↔ (y : V) - f x ∈ H := by
    rw [hm, eq_comm, ← sub_eq_zero, ← map_sub, b.ker]; rfl
  constructor
  · rintro ⟨u, hu, _, ⟨x, hx, rfl⟩, he⟩
    refine ⟨_, (eq ⟨x, hx⟩).mpr ?_⟩
    rw [← he]; simpa using hu
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := a.onto z
    exact ⟨_, (eq x).mp hz, _, ⟨_, x.property, rfl⟩, sub_add_cancel ..⟩

lemma boxOut_eq : boxOut p H' (H ⊔ C.map f) = ENNReal.ofReal d := by
  obtain ⟨a, b, m, e, hd, he⟩ := P.coords
  let := (c₀).toAlgebra
  let L : H' →ₗ[R] (Fin r → O) :=
    { toFun := b.map
      map_add' := map_add _
      map_smul' := fun x y => b.map.map_smulₛₗ x y }
  have hp := boxOut_det p (fun _ => rfl) m
  rw [ite_eq_right (norm_ne_zero_iff.mpr hd), he] at hp
  have eq : (H ⊔ C.map f).comap H'.subtype =
      (m.mulVecLin.restrictScalars R).range.comap L :=
    Submodule.ext (P.coords_mem a b m e)
  rw [← hp, ← boxOut_top_subtype, eq,
    ← boxOut_comap_surjective L b.onto ⊤ (m.mulVecLin.restrictScalars R).range,
    Submodule.comap_top]

lemma cover {q : ℚ} (hq : d < q * logP p) :
    sink q H' ≤ H ⊔ C.map f := by
  have hq0 : 0 ≤ q := by
    have : 0 < (q:ℝ) := pos_of_mul_pos_left (P.nonneg.trans_lt hq) (logP_pos p).le
    exact_mod_cast this.le
  obtain ⟨a, b, m, e, hd, he⟩ := P.coords
  let s := boxBracket p q
  have hdiv : m.det ∣ c₀ s := by
    rw [unitBall.dvd_iff_norm_le]
    change ‖(boxBracket p q).coeff 0‖ ≤ _
    rw [norm_boxBracket_coeff p hq0, ← Real.log_le_log_iff (pRad_pos p _) (norm_pos_iff.mpr hd),
      log_pRad]
    unfold logP at hq
    linarith
  obtain ⟨u, hu⟩ := hdiv
  rintro _ ⟨y, hy, rfl⟩
  let y' : H' := ⟨y, hy⟩
  refine (P.coords_mem a b m e (s • y')).mpr
    ⟨m.adjugate.mulVec (u • b.map y'), ?_⟩
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, b.map.map_smulₛₗ, hu, mul_smul]

end Portico

/-- Bracket-saturation in U. -/
def OpaqueTo (U X : Submodule R V) : Prop :=
  ∀ (x : V) (q : ℚ), x ∈ U → boxBracket p q • x ∈ X → x ∈ X

namespace Gallery

variable (a : Gallery H' H r)
include a

lemma opac : OpaqueTo H' H := by
  intro x q hx hx'
  let y : H' := ⟨x, hx⟩
  have h := (a.ker (boxBracket p q • y)).mpr hx'
  rw [a.map.map_smulₛₗ] at h
  have hn : c₀ (boxBracket p q) ≠ 0 :=
    fun e => boxP_not_dvd_boxBracket p q ((boxP_dvd p _).mpr e)
  exact (a.ker y).mp ((smul_eq_zero.mp h).resolve_left hn)

lemma prime_mul (x : V) (hx : x ∈ H') : p • x ∈ H := by
  apply (a.ker (p • (⟨x, hx⟩ : H'))).mp
  rw [map_nsmul]; ext i; simp [← Nat.cast_smul_eq_nsmul O]

lemma bracket {q : ℚ} (hq : 0 ≤ q) :
    Portico H' H H H' (boxBracket p q • LinearMap.id) r (q * logP p * r) := by
  refine ⟨fun x => H'.smul_mem _ x.2, a, a, c₀ (boxBracket p q) • 1, ?_, ?_, ?_⟩
  · intro x; rw [smul_mulVec, one_mulVec, ← a.map.map_smulₛₗ]; rfl
  · rw [det_smul, det_one, mul_one]
    exact pow_ne_zero _ (fun e => boxP_not_dvd_boxBracket p q ((boxP_dvd p _).mpr e))
  · rw [det_smul, det_one, mul_one, norm_pow, Real.log_pow, Fintype.card_fin]
    rw [show ‖c₀ (boxBracket p q)‖ = _ from norm_boxBracket_coeff p hq, log_pRad]
    unfold logP; ring

variable {U : Submodule (AinfC p) V}

lemma gap_split (hu : H' ≤ U) (ho : OpaqueTo U H') {q : ℚ} (hq : 0 ≤ q) :
    boxOut p U (H ⊔ sink q U) =
    boxOut p U (H' ⊔ sink q U) + ENNReal.ofReal (q * logP p * r) := by
  have hm : H' ⊓ sink q U = sink q H' := by
    refine le_antisymm ?_ (le_inf ?_ (Submodule.map_mono hu))
    · rintro _ ⟨hx, y, hy, rfl⟩
      exact ⟨y, ho y q hy hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩; exact H'.smul_mem _ hy
  rw [boxOut_split hu, ← sup_assoc, sup_eq_left.mpr a.le,
    ← boxOut_inf_right H', sup_comm H, ← inf_sup_assoc_of_le _ a.le, hm, sup_comm _ H]
  exact congrArg (_ + ·) (a.bracket hq).boxOut_eq

lemma rail (hu : H' ≤ U) (ho : OpaqueTo U H') {i} (hr : Rail U H i) :
    Rail U H' (i - r) := by
  have hf (q) : boxOut p U (H' ⊔ sink q U) ≠ ⊤ :=
    (lt_of_le_of_lt (boxOut_mono le_rfl (sup_le_sup a.le le_rfl)) (hr.finite q).lt_top).ne
  refine ⟨hu, fun {x} => ho x, hf, ?_⟩
  intro q hq
  have e := hr.gap hq
  have hq' : 0 ≤ (q : ℝ) * logP p * (r : ℝ) := mul_nonneg
    (mul_nonneg (by positivity) (logP_pos _).le) (by positivity)
  rw [boxGap, a.gap_split hu ho hq, ENNReal.toReal_add (hf q) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq'] at e
  rw [boxGap, mul_sub, ← e]; ring

end Gallery

lemma Portico.comparator [Module ℚ V] {a : ℚ} {Uc Uh : Submodule R V}
    (P : Portico C H C' H' (a • LinearMap.id) r d)
    (hm : Uc.map (a • LinearMap.id) ≤ Uh) (hc : C ≤ Uc)
    (hu : H' ≤ Uh) (ho : OpaqueTo Uh H')
    {i} (hr : Rail Uh H i) :
    Comparator Uc Uh C H C' H' a (i - r) d := by
  obtain ⟨_, b, _⟩ := P.coords
  refine ⟨hm, hc, P.meet, P.contain, b.rail hu ho hr, ?_, ?_, P.cover⟩
  · rw [P.boxOut_eq]; exact ENNReal.ofReal_ne_top
  · rw [boxGap, P.boxOut_eq, ENNReal.toReal_ofReal P.nonneg]

end OAI.NumberTheory.Langlands.LatticeModifications
