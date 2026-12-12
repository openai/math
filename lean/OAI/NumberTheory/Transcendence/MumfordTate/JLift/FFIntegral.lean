module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCone
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFFixed

import Mathlib.Data.Nat.Prime.Factorial

/-!
# Large-prime integral estimates

* The positive cone unit ball maps to integral jets.
* If x ∈ BC and x^q ∈ AC, then t x comes from this ball.
* A map BC → L sends AC into the unit ball. Any AC image of norm
  greater than 1/p has pivot zero.
* The map sends t^n to an element of norm greater than 1/p when
  p is sufficiently large in terms of n.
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


open IsUltrametricDist

namespace Frame

variable (M : Frame p)

/-- A crude large prime threshold for jet-integrality at length n. -/
@[expose] def Enough (p n : ℕ) := 1 + 3*(n+2) ≤ p

private lemma jet_digit {n} (hen : Enough p n) (z : ℚ_[p]) (a : T)
    (hz : ‖z‖ * ‖emb a‖ ^ M.R.r ≤ 1) :
    ‖z‖ * ‖BT.of n (Ainf.teich a)‖ ≤ 1 := by
  have hp := (primeFacts p).2
  rcases le_or_gt ‖z‖ 1 with h|h
  · exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (BT.norm_of_le ..)
  have hbig : (p : ℝ) ≤ ‖z‖ := by
    by_contra! hh
    have hh' : ‖z‖ < (p : ℝ)^(1 : ℤ) := by simpa using hh
    have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).mp hh'
    simp at this; exact h.not_ge this
  unfold Enough at hen
  have hr : M.R.r * (n+2) ≤ 1 := by
    have h1 : 1 + 3*((n:ℝ)+2) ≤ p := by exact_mod_cast hen
    have h2 := mul_le_mul_of_nonneg_right (show 3*((n:ℝ)+2) ≤ p-1 by linarith) M.R.pos.le
    linarith [(M.large (by omega)).2]
  have ha : ‖emb a‖ ≤ (‖emb a‖ ^ M.R.r)^(n+2) := by
    by_cases hh : ‖emb a‖ = 0
    · rw [hh]; positivity
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    push_cast
    exact le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_ge
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)) (norm_emb _) hr)
  calc
    _ ≤ ‖z‖ * ((p:ℝ)^(n+1) * ‖emb a‖) := by
      rw [← Raw.jet_inc, ← Raw.teich_emb]
      exact mul_le_mul_of_nonneg_left (Raw.jet_teich ..) (norm_nonneg _)
    _ ≤ ‖z‖ * (‖z‖^(n+1) * (‖emb a‖ ^ M.R.r)^(n+2)) := by gcongr
    _ ≤ 1 := by rw [← mul_assoc, ← pow_succ', ← mul_pow]; exact pow_le_one₀ (by positivity) hz

lemma cone_integral {n} (hen : Enough p n) {x} (hx : x ∈ M.cone) (hn : ‖x‖ ≤ 1) :
    M.bd x ∈ BD.jetInt p n := by
  rw [bd_eval,BD.inc_mem,BPos.lattice_mem]
  have cl : IsClosed {u | ‖u‖ ≤ 1 → ‖BPos.proj n (M.eval u)‖ ≤ 1} := by
    have h : IsClosed {u : M.A | ¬‖u‖ ≤ 1} := by
      simpa [Metric.closedBall, Set.compl_ofPred] using
        (IsUltrametricDist.isOpen_closedBall (0:M.A) one_ne_zero).isClosed_compl
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact h.union (isClosed_le (M.proj_continuous n).norm continuous_const)
  refine M.cone_induction _ cl ?_ hx hn
  intro c a h
  rw [norm_smul,norm_of] at h
  rw [map_smul,eval_of,map_smul,BPos.proj_of]
  refine le_of_tendsto' ((expand_limit (BT.of n) (BT.norm_of_le _) a).const_smul c).norm fun m => ?_
  rw [Finset.smul_sum]
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [← map_natCast (algebraMap ℚ_[p] (BT p O n)), ← map_pow, ← Algebra.smul_def,
    smul_smul,norm_smul]
  refine M.jet_digit hen _ _ ?_
  rw [norm_mul,norm_pow,norm_p,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (M.R.wt_le a i) (norm_nonneg _)).trans h

private lemma norm_fact {i : ℕ} (hi : i < p) : ‖(i.factorial : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((primeFacts p).1.coprime_factorial_of_lt hi)

lemma t_norm_lower {n} (hen : Enough p (n+1)) (e) :
    (p : ℝ)⁻¹ < ‖M.lo (M.t e)^n‖ := by
  have hp := (primeFacts p).2
  have hx := M.cone.pow_mem (M.cone_t e) n
  rw [← map_pow,M.cone_norm_lo hx]
  by_contra! h
  have h' := M.cone_integral hen (M.cone.smul_mem hx (p : ℚ_[p])⁻¹) (by
    rw [norm_smul,norm_inv,norm_p,inv_mul_le_iff₀ (inv_pos.mpr hp.2.1),mul_one]; exact h)
  rw [map_smul,map_pow,bd_t] at h'
  have b := BD.jetInt_denom (Nat.lt_succ_self _) _ _ h'
  rw [norm_mul,norm_pow,norm_inv,Padic.norm_p,inv_inv,norm_fact (by unfold Enough at hen; omega),
    one_pow,one_mul] at b
  exact hp.1.not_ge b

variable (hp : 5 ≤ p)
include hp

lemma bd_crystal (z) : M.bd (M.crystal hp z) = (BC.inc z : BD p) := by
  rw [bd_eval,eval_crystal,BC.coe_inc,BT.toBD_def]

private lemma low_ex : ∃ g : BC p →ₐ[ℚ_[p]] M.L, Function.Injective g ∧
    ∀ z, g (BC.inc z) = M.lo (M.crystal hp z) :=
  M.bc_embedding (M.lo.comp (M.crystal hp)) (M.lo_injective.comp
    (fun _ _ h => BT.pos_injective (by rw [← M.eval_crystal hp, ← M.eval_crystal hp]; exact congrArg M.eval h)))

def endBC : BC p →ₐ[ℚ_[p]] M.L := (M.low_ex hp).choose

lemma endBC_inc (z) : M.endBC hp (BC.inc z) = M.lo (M.crystal hp z) :=
  (M.low_ex hp).choose_spec.2 z

lemma endBC_t (e) : M.endBC hp (BC.t e) = M.lo (M.t e) := by
  rw [← BC.inc_t,endBC_inc,crystal_t]

private lemma endpoints_zero (z) :
    M.endBC hp (BC.inc z) = M.lo (M.crystal hp z) ∧
    M.endBC hp (BC.φ (BC.inc z)) = M.hi (M.crystal hp z) := by
  rw [endBC_inc,BC.φ_inc,endBC_inc,hi_crystal]
  exact ⟨rfl,rfl⟩

lemma endpoints (x : BC p) (a : M.A) (ha : M.bd a = (x : BD p)) :
    M.endBC hp x = M.lo a ∧ M.endBC hp (BC.φ x) = M.hi a := by
  obtain ⟨n,z,h⟩ := BC.clear (eps p) x
  have g : M.crystal hp z = M.t (eps p)^n * a :=
    M.bd_injective (by rw [bd_crystal,map_mul,map_pow,bd_t,ha,← h,← BC.coe_t]; rfl)
  have h0 := M.endpoints_zero hp z
  have ht : M.endBC hp (BC.φ (BC.t (eps p))) = M.hi (M.t (eps p)) := by
    rw [BC.φ_t,map_mul,map_natCast,endBC_t,hi_t]
  rw [g,← h,map_mul,map_pow,endBC_t,map_mul,map_pow,
      map_mul,map_pow,map_mul,map_pow,ht,map_mul,map_pow] at h0
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ (M.lo_ne (M.t_ne _))) h0.1,
    mul_left_cancel₀ (pow_ne_zero _ (M.hi_ne (M.t_ne _))) h0.2⟩

/-! ## Power test -/

/-- An element of BC whose power is annular is itself annular.
We just need to test at t. -/
private lemma root_bd {q : ℕ} (hq : q ≠ 0) (x : BC p) (a : M.A)
    (ha : M.bd a = (x : BD p)^q) :
    ∃ b, M.bd b = (x : BD p) := by
  obtain ⟨n,z,h⟩ := BC.clear (eps p) x
  have ex : ∃ b, M.bd b = BD.t (eps p)^n * (x : BD p) :=
    ⟨M.crystal hp z,by rw [bd_crystal,← h,← BC.coe_t]; rfl⟩
  clear h
  induction n with
  | zero => simpa using ex
  | succ n ih =>
    obtain ⟨b,hb⟩ := ex
    have g : b^q = (M.t (eps p)^(n+1))^q * a :=
      M.bd_injective (by rw [map_pow,hb,mul_pow,map_mul,map_pow,map_pow,bd_t,ha])
    have hd : M.t (eps p) ∣ b := by
      rw [dvd_iff_res]
      by_contra h
      apply pow_ne_zero q h
      rw [← map_pow,← map_pow,g,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,
        res_t,zero_pow (Nat.succ_ne_zero _),zero_pow hq,zero_mul]
    obtain ⟨v,rfl⟩ := hd
    exact ih ⟨v,mul_left_cancel₀ (BD.t_ne (eps p)) (by rw [← bd_t,← map_mul,hb,bd_t,
      pow_succ',mul_assoc])⟩

def ac (x : BC p) : Prop := ∃ z, ‖z‖ ≤ 1 ∧ x = BC.inc z

omit hp in
lemma ac_φ {x : BC p} (hx : ac x) : ac (BC.φ x) := by
  obtain ⟨z,hz,rfl⟩ := hx; exact ⟨_,(BT.norm_φ z).trans hz,BC.φ_inc z⟩

omit hp in
lemma ac_bd {x} (hx : x ∈ ACBD p) : ∃ y : BC p, (y : BD p) = x ∧ ac y := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨BC.inc (BT.inc z),BC.coe_inc _,_, BT.norm_inc_le _,rfl⟩

lemma end_ac {x} (hx : ac x) : ‖M.endBC hp x‖ ≤ 1 := by
  obtain ⟨z,hz,rfl⟩ := hx; rw [endBC_inc]
  exact (M.norm_lo_le _).trans ((M.crystal_bound hp z).trans hz)

lemma t_small (e) : ‖M.t e‖ ≤ 1 := by
  rw [← M.crystal_t hp]; exact (M.crystal_bound hp _).trans (BT.norm_t_le ..)

private lemma end_of_pow {q : ℕ} (hq : q ≠ 0) {x} (hx : ac (x^q)) :
    ‖M.endBC hp x‖ ≤ 1 := by
  have h := M.end_ac hp hx
  rw [map_pow,norm_pow] at h
  by_contra! h'
  exact h.not_gt (one_lt_pow₀ h' hq)

include M in
lemma root_jet {n} (hen : Enough p n) {q : ℕ} (hq : q ≠ 0) (e)
    (x : BC p) (hx : ac (x^q)) :
    BD.t e * (x : BD p) ∈ BD.jetInt p n := by
  let I := {y : BC p // ac (y^q)}
  let s (i : I) : I := ⟨BC.φ i.val,by rw [← map_pow]; exact ac_φ i.prop⟩
  have ex (i : I) : ∃ b, M.bd b = (i.val : BD p) := by
    obtain ⟨z,_,hz⟩ := i.prop
    exact M.root_bd hp hq i.val (M.crystal hp z) (by rw [bd_crystal,← hz]; rfl)
  choose b hb using ex
  have low (i) := (M.endpoints hp _ _ (hb i)).1
  have high (i) : M.hi (b i) = M.lo (b (s i)) :=
    (M.endpoints hp _ _ (hb i)).2.symm.trans (low (s i))
  have bound (i) : ‖M.t e * b i‖ ≤ 1 := by
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (M.t_small hp _)).trans ?_)
    rw [norm_A,high,← low,← low]
    exact max_le (M.end_of_pow hp hq i.prop) (M.end_of_pow hp hq (s i).prop)
  have h := M.cone_family s (fun _ => p) (fun _ => (Padic.norm_p ..).le)
    (fun i => M.t e * b i) (fun i => by
      rw [map_mul,map_mul,high,hi_t,Algebra.smul_def,map_natCast,mul_assoc])
      1 zero_lt_one bound ⟨x,hx⟩
  have d := M.cone_integral hen h (bound _)
  rw [map_mul,bd_t,hb] at d
  exact d

/-! ## Leader on AC -/


omit hp in
private lemma low_term {i : ℕ} (h : i < p) (e : Cyclo p O) (a : B) :
    ∃ b, BT.of ⊤ a * BT.inc (PD.γ ⊤ ⊤ e i) = BT.of ⊤ b := by
  have hu : IsUnit (i.factorial : B) := by
    have := ((primeFacts p).1.coprime_factorial_of_lt h).isCoprime.map (Int.castRingHom B)
    rw [map_natCast,map_natCast] at this
    obtain ⟨x,y,g⟩ := this
    exact (IsUnit.mul_iff.mp ((Ainf.whole p _).unit (x:=y * ↑i.factorial)
      ⟨-x, by linear_combination g⟩)).2
  obtain ⟨z,hz⟩ := hu.dvd (a:=Ainf.ξ e ^ i)
  refine ⟨a*z, ?_⟩
  rw [map_mul,bt_fac,hz,map_mul,map_natCast, ← map_natCast (algebraMap ℚ_[p] C),
    ← Algebra.smul_def, inv_smul_smul₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero)]

open PadicComplex in
private lemma high_gamma {i : ℕ} (h : p ≤ i) (e) :
    ‖M.crystal hp (BT.inc (PD.γ ⊤ ⊤ e i))‖ ≤ (p : ℝ)⁻¹ := by
  rw [bt_fac,map_smul,crystal_of,map_pow,norm_smul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr i.factorial_ne_zero))]
  refine (_root_.norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) (M.ξ_bound hp _) _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (LogTheory.le_norm_factorial p _ _) (by positivity))))
  rw [← expRadius_pow, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le (by omega)

private lemma ac_approx {x} (hx : ‖x‖ ≤ 1) :
    ∃ a, ‖M.crystal hp x - M.of a‖ ≤ (p : ℝ)⁻¹ := by
  refine unit_induction (eps p) (fun y => ∃ a, ‖M.crystal hp y - M.of a‖ ≤ (p : ℝ)⁻¹)
    ?_ ?_ ?_ x hx
  · refine (show IsClosed {z | ∃ a, ‖z - M.of a‖ ≤ (p : ℝ)⁻¹} from ?_).preimage
      (M.crystal_continuous hp)
    refine isClosed_of_closure_subset (fun z hz => ?_)
    obtain ⟨y,⟨a,ha⟩,hy⟩ := Metric.mem_closure_iff.mp hz _ (inv_pos.mpr (primeFacts p).2.2.1)
    exact ⟨a,tri (by rw [← dist_eq_norm]; exact hy.le) ha⟩
  · intro i a
    rcases lt_or_ge i p with h|h
    · obtain ⟨b,g⟩ := low_term h (eps p) a
      exact ⟨b,by rw [g,crystal_of,sub_self,norm_zero]; positivity⟩
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero,map_mul,crystal_of]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (M.norm_of_le _)).trans (M.high_gamma hp h _))
  · rintro y z ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, ?_⟩
    rw [map_add,map_add,add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le ha hb)

lemma pivot_ac {x} (hx : ac x) (h : (p : ℝ)⁻¹ < ‖M.endBC hp x‖) :
    M.pivot (M.endBC hp x) = 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [endBC_inc] at h ⊢
  obtain ⟨a,ha⟩ := M.ac_approx hp hz
  have c : Close (M.lo (M.crystal hp z)) (M.lo (M.mon 0 (emb (Ainf.red a)))) := by
    rw [Close,← map_sub,mon_teich]
    exact ((M.norm_lo_le _).trans (tri ha (M.leading_digit a))).trans_lt h
  rw [M.pivot_close c,M.low.pivot_mon]
  intro g
  exact c.symm.ne (by rw [g,mon_zero,map_zero])

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
