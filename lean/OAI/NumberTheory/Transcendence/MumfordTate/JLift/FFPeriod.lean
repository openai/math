module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCrystalMap
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCycle

/-!
# Mapping crystalline periods to the annulus

We get an injective map via Frobenius (`shift`) at all primes, and
an unshifted map (`crystal`) when p ≥ 5. Construct t and deduce its
divisor properties, and injectivity of evaluation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

local notation "C" => BT p O ⊤
local notation "V" => AC p O


open PadicComplex

open IsUltrametricDist

namespace Frame

variable (M : Frame p)

lemma leading_digit (x : B) :
    ‖M.of x - M.teich (emb (Ainf.red x))‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y,hy⟩ := Ainf.red_eq.mp (Ainf.red_teich (Ainf.red x)).symm
  rw [teich_emb, ← map_sub, hy,map_mul,map_natCast,
    ← map_natCast (algebraMap ℚ_[p] M.A), ← Algebra.smul_def,norm_smul,norm_p]
  exact mul_le_of_le_one_right (by positivity) (M.norm_of_le y)

lemma of_bound (x : B) :
    ‖M.of x‖ ≤ max (p : ℝ)⁻¹ (‖emb (Ainf.red x)‖ ^ M.R.r) := by
  rw [norm_of, ← M.val_of]
  refine bound_move (x:=M.lo (M.teich _)) ?_ (by rw [norm_lo_teich]; exact le_max_right ..)
  rw [norm_sub_rev, ← map_sub]
  exact ((M.norm_lo_le _).trans (M.leading_digit x)).trans (le_max_left ..)

lemma red_ξ (e : Cyclo p O) : ‖emb (Ainf.red (Ainf.ξ e))‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y,h⟩ := Ainf.red_eq.mp (Ainf.red_teich (Ainf.red (Ainf.ξ e)))
  rw [norm_emb_sharp,sharp_eq,sub_eq_iff_eq_add.mp h,map_add,
    (Ainf.full_zero _ e _).mpr dvd_rfl,add_zero,map_mul,map_natCast,norm_mul,norm_p_O]
  exact mul_le_of_le_one_right (by positivity) (norm_le_one _)

lemma φξ_bound (e : Cyclo p O) : ‖M.of (Ainf.φ (Ainf.ξ e))‖ ≤ (p : ℝ)⁻¹ := by
  have hp := (primeFacts p).2
  refine (M.of_bound _).trans (max_le le_rfl ?_)
  rw [Ainf.red_φ,map_pow,norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (red_ξ e) (zero_lt_one.trans M.lower).le).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hp.2.1) hp.2.2.le M.lower.le)

lemma ξ_bound (hp : 5 ≤ p) (e : Cyclo p O) :
    ‖M.of (Ainf.ξ e)‖ ≤ expRadius p ^ 2 := by
  refine (M.of_bound _).trans (max_le ?_ ?_)
  · rw [← expRadius_pow]
    exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le (by omega)
  refine (Real.rpow_le_rpow (norm_nonneg _) (red_ξ e) M.R.pos.le).trans ?_
  rw [← expRadius_pow, ← Real.rpow_natCast_mul (expRadius_pos p).le,
    Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (expRadius_pos p) (expRadius_lt_one p).le
    (by simpa using (M.large hp).1.le)

private lemma shift_ex :
    ∃ g : C →ₐ[ℚ_[p]] M.A, Continuous g ∧ (∀ x, ‖g x‖ ≤ ‖x‖) ∧
      ∀ a, g (BT.of ⊤ a) = M.of (Ainf.φ a) :=
  bt_lift (M.of.comp Ainf.φ.toRingHom) (fun _ => M.norm_of_le _) (eps p)
    ((M.φξ_bound _).trans (inv_p_le_expRadius p))

def shift : C →ₐ[ℚ_[p]] M.A := M.shift_ex.choose
lemma shift_continuous : Continuous M.shift := M.shift_ex.choose_spec.1
lemma shift_bound (x) : ‖M.shift x‖ ≤ ‖x‖ := M.shift_ex.choose_spec.2.1 x
lemma shift_of (a) : M.shift (BT.of ⊤ a) = M.of (Ainf.φ a) := M.shift_ex.choose_spec.2.2 a

section
variable (hp : 5 ≤ p)
include hp

private lemma crystal_ex :
    ∃ g : C →ₐ[ℚ_[p]] M.A, Continuous g ∧ (∀ x, ‖g x‖ ≤ ‖x‖) ∧
      ∀ a, g (BT.of ⊤ a) = M.of a :=
  bt_lift M.of M.norm_of_le (eps p)
    ((M.ξ_bound hp _).trans (pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le (by decide)))

def crystal : C →ₐ[ℚ_[p]] M.A := (M.crystal_ex hp).choose
lemma crystal_continuous : Continuous (M.crystal hp) := (M.crystal_ex hp).choose_spec.1
lemma crystal_bound (x) : ‖M.crystal hp x‖ ≤ ‖x‖ := (M.crystal_ex hp).choose_spec.2.1 x
lemma crystal_of (a) : M.crystal hp (BT.of ⊤ a) = M.of a := (M.crystal_ex hp).choose_spec.2.2 a

lemma eval_crystal (x) : M.eval (M.crystal hp x) = BT.pos x := by
  refine BPos.proj_ext fun n => ?_
  rw [BT.proj_pos]
  exact bt_ext ((BPos.proj n).comp (M.eval.comp (M.crystal hp))) (BT.proj n)
    ((M.proj_continuous n).comp (M.crystal_continuous hp)) (BT.continuous_lower _)
    (fun a => by rw [AlgHom.comp_apply,AlgHom.comp_apply,crystal_of,eval_of,BPos.proj_of,
      BT.proj,BT.lower_of]) x

lemma hi_crystal (x) : M.hi (M.crystal hp x) = M.lo (M.crystal hp (BT.φ x)) :=
  bt_ext (M.hi.comp (M.crystal hp)) (M.lo.comp ((M.crystal hp).comp BT.φ))
    (M.continuous_hi.comp (M.crystal_continuous hp))
    (M.continuous_lo.comp ((M.crystal_continuous hp).comp BT.continuous_φ))
    (fun a => by simp only [AlgHom.comp_apply,BT.φ_of,crystal_of,hi_of]) x
end

lemma eval_shift (x) : M.eval (M.shift x) = BT.pos (BT.φ x) := by
  refine BPos.proj_ext fun n => ?_
  rw [BT.proj_pos]
  exact bt_ext ((BPos.proj n).comp (M.eval.comp M.shift)) ((BT.proj n).comp BT.φ)
    ((M.proj_continuous n).comp M.shift_continuous)
    ((BT.continuous_lower _).comp BT.continuous_φ)
    (fun a => by simp only [AlgHom.comp_apply,BT.φ_of,shift_of,eval_of,BPos.proj_of,
      BT.proj,BT.lower_of]) x

lemma shift_injective : Function.Injective M.shift :=
  fun _ _ h => BT.φ_injective (BT.pos_injective (by rw [← eval_shift,← eval_shift,h]))

lemma hi_shift (x) : M.hi (M.shift x) = M.lo (M.shift (BT.φ x)) :=
  bt_ext (M.hi.comp M.shift) (M.lo.comp (M.shift.comp BT.φ))
    (M.continuous_hi.comp M.shift_continuous)
    (M.continuous_lo.comp (M.shift_continuous.comp BT.continuous_φ))
    (fun a => by simp only [AlgHom.comp_apply,BT.φ_of,shift_of,hi_of]) x

/-! ## t -/

@[expose] def t (e : Cyclo p O) : M.A :=
  (p : ℚ_[p])⁻¹ • M.shift (BT.t e ⊤)

lemma eval_t (e) : M.eval (M.t e) = BPos.t e := by
  rw [t,map_smul,eval_shift,BT.φ_t,map_mul,map_natCast,BPos.pos_t,
    ← map_natCast (algebraMap ℚ_[p] (BDPlus p)), ← Algebra.smul_def,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero)]

lemma hi_t (e) : M.hi (M.t e) = p * M.lo (M.t e) := by
  rw [t,map_smul,map_smul,hi_shift,BT.φ_t,map_mul,map_natCast,map_mul,map_natCast,mul_smul_comm]

lemma eval_t_ne (e) : M.eval (M.t e) ≠ 0 :=
  fun h => BD.t_ne e (by rw [← BD.inc_t, ← eval_t, h,map_zero])

lemma t_ne (e) : M.t e ≠ 0 := fun h => M.eval_t_ne e (by rw [h,map_zero])

lemma width_t (e) : M.width (M.t e) = 1 := by
  rw [width,hi_t,M.pivot_mul M.p_ne (M.lo_ne (M.t_ne e)),pivot_p,add_sub_cancel_right]

lemma res_t (e) : BDPlus.θ p (M.eval (M.t e)) = 0 := by
  rw [eval_t, ← BD.inc_fil_one, ← Int.natCast_one,BD.inc_fil_nat,BPos.mem_fil_t e,
    pow_one]

lemma dvd_iff_res (e) (x) : M.t e ∣ x ↔ BDPlus.θ p (M.eval x) = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; rw [map_mul,map_mul,res_t,zero_mul]
  intro hx
  obtain ⟨z,hz⟩ := M.width_division x _ (M.t_ne e)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  by_contra h
  have hw := hz.resolve_left h
  rw [width_t] at hw
  have hu := (M.unit_iff_width h).mpr (by linarith [M.width_nonneg (x - M.t e*z)])
  exact ((hu.map M.eval).map (BDPlus.θ p)).ne_zero (by
    rw [map_sub,map_mul,map_sub,map_mul,hx,res_t,zero_mul,sub_self])

lemma eval_injective : Function.Injective M.eval := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x using (measure (fun x => (M.width x).toNat)).wf.induction with
  | h x ih =>
    intro hx
    by_contra h
    obtain ⟨y,rfl⟩ := (M.dvd_iff_res (eps p) x).mpr (by rw [hx,map_zero])
    have ny := right_ne_zero_of_mul h
    rw [map_mul] at hx
    refine ny (ih y ?_ ((mul_eq_zero.mp hx).resolve_left (M.eval_t_ne _)))
    change (M.width y).toNat < (M.width _).toNat
    rw [M.width_mul (M.t_ne _) ny,width_t]
    have := M.width_nonneg y; omega

lemma crystal_t (hp : 5 ≤ p) (e) : M.crystal hp (BT.t e ⊤) = M.t e :=
  M.eval_injective (by rw [eval_crystal, BPos.pos_t, eval_t])

@[expose] def bd : M.A →ₐ[ℚ_[p]] BD p := ((BD.inc p).restrictScalars ℚ_[p]).comp M.eval

lemma bd_eval (x) : M.bd x = BD.inc p (M.eval x) := rfl

lemma bd_injective : Function.Injective M.bd := (BD.inj p).comp M.eval_injective

lemma bd_t (e) : M.bd (M.t e) = BD.t e := by rw [bd_eval,eval_t,BD.inc_t]

lemma bd_scalar (x) : M.bd (M.scalar x) = algebraMap K _ x := by
  rw [bd_eval,eval_scalar]; exact (BD.inc p).commutes x.val

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
