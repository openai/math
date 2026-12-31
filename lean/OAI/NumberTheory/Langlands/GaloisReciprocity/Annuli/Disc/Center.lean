module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc.Rinse
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Deck
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Local disc at θ
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

section Scale

variable (p : ℕ) [Fact p.Prime]

def pp (i : ℤ) := (p:ℚ_[p]) ^ i

lemma pp_norm (i) : ‖pp p i‖ = pRad p i := Spindle.norm_pi_int _

lemma pp_ne (i) : pp p i ≠ 0 :=
  norm_pos_iff.mp ((pp_norm p i).symm ▸ pRad_pos p i)

@[simp] lemma pp_neg (i) : pp p (-i) = (pp p i)⁻¹ := zpow_neg ..

end Scale

open Spindle

variable (p : ℕ) [Fact p.Prime] [Theory]

abbrev Hub := Bt p (Cp p) .unit
def bar : Hub p := xiP p (Cp p) _

variable (a : ℕ)

def peg : Hub p := pp p (-(a + 1:ℕ)) • bar p

def room := Rinse.make (peg p a)

def Pad := (room p a).ring

instance : NormedCommRing (Pad p a) := (room p a).inst
instance : CompleteSpace (Pad p a) := (room p a).complete
instance : IsUltrametricDist (Pad p a) := inferInstanceAs (IsUltrametricDist (room p a).ring)

instance : Algebra ℚ_[p] (Pad p a) :=
  ((room p a).enter.comp (algebraMap ℚ_[p] (Hub p))).toAlgebra

def arrive : Hub p →ₐ[ℚ_[p]] Pad p a where
  __ := (room p a).enter
  commutes' _ := rfl

lemma arrive_norm (x) : ‖arrive p a x‖ ≤ ‖x‖ := (room p a).norm_le x

lemma dense : DenseRange (arrive p a) := (room p a).dense

instance : NormedAlgebra ℚ_[p] (Pad p a) where
  norm_smul_le c y := by
    rw [Algebra.smul_def, ←(arrive p a).commutes]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      ((arrive_norm ..).trans (by simp)) (norm_nonneg _))

def pin := arrive p a (peg p a)

/-- Universal property (used to extend theta, and near-identity motion). -/
lemma extend {B : Type} [NormedCommRing B] [IsUltrametricDist B]
    [CompleteSpace B] [Algebra ℚ_[p] B]
    (f : Hub p →ₐ[ℚ_[p]] B) (h : ∀ x, ‖f x‖ ≤ ‖x‖) (u : ‖f (peg p a)‖ ≤ 1) :
    ∃ g : Pad p a →ₐ[ℚ_[p]] B,
      (∀ x, g (arrive p a x) = f x) ∧ ∀ y, ‖g y‖ ≤ ‖y‖ := by
  obtain ⟨g, e, k⟩ := (room p a).lift f.toRingHom h u
  exact ⟨{ g with commutes' := fun c => (e _).trans (f.commutes c) }, e, k⟩

variable [Theta] [Divisors]

lemma norm_bar : ‖bar p‖ = pRad p 1 := by
  rw [bar, B.norm_unit, gauss_xiP (by simp)]
  simp [pRad, Real.rpow_neg (Nat.cast_nonneg p)]

lemma norm_peg : ‖peg p a‖ = pRad p (-a) := by
  rw [peg, norm_smul, pp_norm, norm_bar, ←pRad_add]
  push_cast; congr 1; ring

omit [Theta] [Divisors] in
lemma peg_bar : Associated (bar p) (peg p a) := by
  rw [peg, Algebra.smul_def, mul_comm]
  obtain ⟨u, e⟩ := (isUnit_iff_ne_zero.mpr (pp_ne p (-(a + 1:ℕ)))).map
    (algebraMap _ (Hub p))
  exact ⟨u, by rw [e]⟩

lemma bar_dvd (x) : bar p ∣ x ↔ theta p (Cp p) x = 0 := by
  rw [bar, xiP_dvd_iff (by simp)]
  simp

lemma ev_exists : ∃ g : Pad p a →ₐ[ℚ_[p]] Cp p,
    (∀ x, g (arrive p a x) = theta p (Cp p) x) ∧ ∀ y, ‖g y‖ ≤ ‖y‖ := by
  apply extend _ _ _ norm_theta_le
  rw [(bar_dvd p _).mp (peg_bar p a).dvd, norm_zero]
  exact zero_le_one

def ev := (ev_exists p a).choose

lemma ev_arrive (x) : ev p a (arrive p a x) = theta p (Cp p) x :=
  (ev_exists p a).choose_spec.1 x

lemma eval_norm (y) : ‖ev p a y‖ ≤ ‖y‖ := (ev_exists p a).choose_spec.2 y

instance : NormOneClass (Pad p a) := by
  constructor
  exact le_antisymm (by simpa using arrive_norm p a 1) (by simpa using eval_norm p a 1)

lemma ev_pin : ev p a (pin p a) = 0 := by
  rw [pin, ev_arrive, ←bar_dvd]
  exact (peg_bar p a).dvd

lemma pin_mul (y) : ‖pin p a * y‖ = ‖y‖ := by
  refine (room p a).tight ?_ y
  intro z
  rw [norm_mul, norm_peg]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (by rw [←pRad_zero p, pRad_le_pRad]; simp)

lemma norm_pin : ‖pin p a‖ = 1 := by simpa using pin_mul p a 1

lemma pin_iso : Isometry (fun y => pin p a * y) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ←mul_sub, pin_mul]

lemma pin_reg : IsRegular (pin p a) :=
  ⟨(pin_iso p a).injective, fun x y h => (pin_iso p a).injective
    ((mul_comm _ x).trans (h.trans (mul_comm y _)))⟩

omit [Divisors] in
lemma theta_lift (z : Cp p) :
    ∃ x, theta p (Cp p) x = z ∧ ‖x‖ ≤ ‖z‖ := by
  obtain ⟨x, rfl⟩ := Tilt.surjective_sharp (p:=p) z
  refine ⟨_, theta_teich _, ?_⟩
  rw [B.norm_unit, B.gauss_teich (by simp) _ (fun h => False.elim h), Real.rpow_one]
  simp

lemma ev_lift (z : Cp p) : ∃ y, ev p a y = z ∧ ‖y‖ ≤ ‖z‖ := by
  obtain ⟨x, e, g⟩ := theta_lift p z
  exact ⟨_, (ev_arrive p a _).trans e, (arrive_norm ..).trans g⟩

lemma pin_dvd (y) : pin p a ∣ y ↔ ev p a y = 0 := by

  constructor
  · rintro ⟨_, rfl⟩
    rw [map_mul, ev_pin, zero_mul]
  intro h
  have hc := (pin_iso p a).isClosedEmbedding.isClosed_range
  suffices y ∈ Set.range (fun z => pin p a * z) from
    this.elim fun z hz => ⟨z, hz.symm⟩
  rw [←hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨x, hx⟩ := (dense p a).exists_dist_lt y he
  obtain ⟨u, e, g⟩ := theta_lift p (theta p (Cp p) x)
  obtain ⟨z, hz⟩ : peg p a ∣ x - u :=
    (peg_bar p a).symm.dvd.trans ((bar_dvd ..).mpr (by rw [map_sub, e, sub_self]))
  refine ⟨arrive p a (x - u), ⟨arrive p a z, by rw [hz, map_mul, pin]⟩, ?_⟩
  rw [map_sub, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [dist_eq_norm] at hx
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx
    ((arrive_norm ..).trans_lt (g.trans_lt ?_)))
  simpa [map_sub, ev_arrive, h] using ((eval_norm ..).trans_lt hx)

omit [Theta] [Divisors] in
lemma arrive_bar : arrive p a (bar p) = pp p (a + 1:ℕ) • pin p a := by
  rw [pin, peg, map_smul, pp_neg, smul_inv_smul₀ (pp_ne p _)]

lemma norm_arrive_bar : ‖arrive p a (bar p)‖ = pRad p (a + 1) := by
  rw [arrive_bar, norm_smul, norm_pin, mul_one, pp_norm]
  push_cast; rfl

lemma shrink (x) (h : theta p (Cp p) x = 0) :
    ‖arrive p a x‖ ≤ pRad p a * ‖x‖ := by
  obtain ⟨z, rfl⟩ := (bar_dvd ..).mpr h
  rw [map_mul, norm_mul (bar p), norm_bar, ←mul_assoc, ←pRad_add, ←norm_arrive_bar]
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (arrive_norm ..) (norm_nonneg _))

omit [Theta] [Divisors] in
lemma assoc_pin : Associated (arrive p a (bar p)) (pin p a) :=
  (peg_bar p a).map _

lemma pin_t : Associated (arrive p a (t p (Cp p) .unit)) (pin p a) :=
  (associated_xiP_t_unit.symm.map _).trans (assoc_pin p a)

lemma arrive_inj [TLaws] : Function.Injective (arrive p a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply t_sep
  intro n
  refine (associated_xiP_t_unit.symm.pow_pow.dvd).trans ?_
  refine ((peg_bar p a).pow_pow.dvd).trans ?_
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have e : theta p (Cp p) x = 0 := by rw [←ev_arrive p a, hx, map_zero]
    obtain ⟨z, rfl⟩ := (peg_bar p a).symm.dvd.trans ((bar_dvd ..).mpr e)
    rw [map_mul] at hx
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (ih z ((pin_reg p a).1 (hx.trans (mul_zero _).symm)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
