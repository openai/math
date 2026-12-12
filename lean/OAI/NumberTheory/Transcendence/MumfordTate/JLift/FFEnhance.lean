module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PMTSpec
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Constants
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFIntegral

/-!
# Integral enhancement via annulus bounds and algebraic constants

Suppose two finite families x,y in BC⟨Qpbar⟩ pair to t^N, with all
xy entries and individual q-th powers in AC. For p sufficiently large:

1. Some y entry has y^q large in the lo norm on BC, in particular its
   q-th power has pivot zero.
2. By constant-field regularity y is a constant times a BC element.
   The constant has q-th power in unram, and pivot now implies it has
   integral valuation. Thus the constant itself lies in unram, y in BC.
3. All x entries then descend to BC and we conclude jet bounds from
   x^q ∈ AC.
-/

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

variable (hp : 5 ≤ p)

variable {q : ℕ}

private lemma unit_root {a : Qpbar p} (ha : ‖a‖ = 1)
    (hq : ¬p ∣ q) (h : a^q ∈ K) : a ∈ K := by
  have ne : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zero_lt_one)
  refine (mem_unram p).mpr fun g hg => (div_eq_one_iff_eq ne).mp ?_
  refine eq_of_pow_eq_one hq ?_ (one_pow _) ?_
  · rw [div_pow, ← map_pow,(mem_unram p).mp h g hg,div_self (pow_ne_zero _ ne)]
  · rw [div_sub_one ne,norm_div,ha,div_one]
    simpa using isGeoFrob_one.mpr hg a ha.le

private lemma int_root {a : Qpbar p} (hq : ¬p ∣ q) (h : a^q ∈ K)
    (k : ℤ) (haa : ‖a‖ = (p : ℝ)^k) : a ∈ K := by
  let z := (p : Qpbar p)^k
  have hz : z ∈ K := (unram p).pow_mem ((unram p).natCast_mem _) _
  have nz : z ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero)
  have hn : ‖a*z‖ = 1 := by
    unfold z
    rw [norm_mul,haa,norm_zpow,norm_p,inv_zpow,mul_inv_cancel₀]
    exact zpow_ne_zero _ (primeFacts p).2.2.1.ne'
  have hm := unit_root hn hq (by rw [mul_pow]; exact (unram p).mul_mem h (pow_mem hz _))
  exact mul_div_cancel_right₀ a nz ▸ (unram p).div_mem hm hz

private lemma norm_as_pivot (j : K →ₐ[ℚ_[p]] M.L) {a} (ha : j a ≠ 0) :
    ‖a‖ = (p : ℝ)^(-M.pivot (j a)) := by
  have hm := (isometry_algHom j).norm_map_of_map_zero (map_zero _) a
  obtain ⟨n,hn⟩ := unramNorm_unram p a (fun h => ha (by rw [h,map_zero]))
  have e : M.pivot (j a) = -n :=
    (M.has_pivot ha).unique (by
      simpa only [hm,hn,inv_zpow,zpow_neg,inv_inv] using M.R.has_p_zpow p (-n))
  rw [e,neg_neg,hn]

private lemma pivot_pow' {b} (hb : b ≠ 0) (q : ℕ) :
    M.pivot (b^q) = q * M.pivot b := by
  induction q with
  | zero => simp [pivot_one]
  | succ q ih => rw [pow_succ,M.pivot_mul (pow_ne_zero _ hb) hb,ih,Nat.cast_succ,add_mul,one_mul]

private lemma large_root (cr : ConstRegular (BC p))
    (hq : 0 < q) (hq' : ¬p ∣ q) {x : BD p} (hx : x ∈ enlarge (BC p))
    (z : BC p) (hz : (z : BD p) = x^q) (ha : ac z)
    (hl : (p:ℝ)⁻¹ < ‖M.endBC hp z‖) :
    x ∈ BC p ∧ x ≠ 0 := by
  have nz := norm_pos_iff.mp ((inv_pos.mpr (primeFacts p).2.2.1).trans hl)
  have nx : x ≠ 0 := by
    intro h
    have e : z = 0 := Subtype.ext (by rw [hz,h,zero_pow hq.ne'];rfl)
    exact nz (by rw [e,map_zero])
  refine ⟨?_,nx⟩
  obtain ⟨a,b,hu,hb,rfl⟩ := cr.of_pow hx hq (by rw [← hz]; exact mem_fracB z.prop)
  let u : K := ⟨a^q,hu⟩
  let v : BC p := ⟨b,hb⟩
  have e : z = BC.unram p u * v ^ q := by
    apply Subtype.ext
    rw [hz,mul_pow, ← map_pow]
    change _ = (BC.unram p u : BD p) * b^q
    rw [BC.coe_unram]; rfl
  have h0 := M.pivot_ac hp ha hl
  rw [e,map_mul,map_pow] at nz h0
  obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp nz
  have nv' : M.endBC hp v ≠ 0 := fun h => nv (by rw [h,zero_pow hq.ne'])
  rw [M.pivot_mul nu nv,M.pivot_pow' nv'] at h0
  refine mul_mem (cr.mem_alg _ (int_root hq' hu (M.pivot (M.endBC hp v)) ?_)) hb
  apply (pow_left_inj₀ (norm_nonneg a) (by positivity) hq.ne').mp
  have h1 : ‖a^q‖ = (p:ℝ)^(-M.pivot (M.endBC hp (BC.unram p u))) :=
    M.norm_as_pivot ((M.endBC hp).comp (BC.unram p)) (a:=u) nu
  rw [← norm_pow,h1, show -_ = M.pivot (M.endBC hp v) * (q:ℤ) by linarith, zpow_mul,zpow_natCast]

include M hp in
private lemma enhance (cr : ConstRegular (BC p)) {N n : ℕ} (hn : Enough p n)
    (hN : Enough p (N*q+1)) (hq : 0 < q) (hq' : ¬ p ∣ q)
    {ι : Type} [Fintype ι] (e : Cyclo p O) (x y : ι → BD p)
    (hx : ∀ i, x i ∈ enlarge (BC p)) (hy : ∀ i, y i ∈ enlarge (BC p))
    (pair : ∑ i, x i * y i = BD.t e ^ N)
    (ax : ∀ i, x i ^ q ∈ ACBD p) (ay : ∀ i, y i ^ q ∈ ACBD p)
    (axy : ∀ i j, x i * y j ∈ ACBD p) (i) :
    x i ∈ BC p ∧ BD.t e * x i ∈ BD.jetInt p n := by
  choose u eu au using fun i => ac_bd (ax i)
  choose v ev av using fun i => ac_bd (ay i)
  choose w ew aw using fun i j => ac_bd (axy i j)
  have eq : ∑ i, w i i = BC.t e ^ N := by
    apply (show Function.Injective (BC p).val from Subtype.val_injective)
    rw [map_sum,map_pow]
    change ∑ i, (w i i : BD p) = (BC.t e : BD p)^N
    simpa only [ew,BC.coe_t]
  let f := M.endBC hp
  have s : (p:ℝ)⁻¹ < ‖∑ i, f (w i i)‖ ^ q := by
    unfold f
    rw [← map_sum,eq,map_pow,endBC_t,← norm_pow, ← pow_mul]
    exact M.t_norm_lower hN e
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun i => ‖f (w i i)‖) ⟨i,Finset.mem_univ _⟩
  have h : (p:ℝ)⁻¹ < ‖f (v j)‖ := by
    have hmul : w j j ^ q = u j * v j := Subtype.ext
      (show (w j j : BD p) ^ q = (u j : BD p) * (v j : BD p) by rw [ew,mul_pow,eu,ev])
    calc
      _ < ‖f (w j j)‖ ^ q := s.trans_le (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hj) _)
      _ ≤ _ := by
        rw [← norm_pow, ← map_pow,hmul,map_mul,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (M.end_ac hp (au j))
  obtain ⟨my,ny⟩ := M.large_root hp cr hq hq' (hy j) _ (ev j) (av j) h
  have mx := cr.of_mul (hx i) my ny (by rw [← ew]; exact (w i j).prop)
  let z : BC p := ⟨_,mx⟩
  have hz : ac (z ^ q) := (Subtype.ext (eu i) : u i = z ^ q) ▸ au i
  exact ⟨mx,M.root_jet hp hn hq.ne' e z hz⟩

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction

namespace OAI.NumberTheory.Transcendence.Deep

open FF.Construction Filter

public theorem IntegralEnhancement.assemblyStep : BCFixed → IntegralEnhancement := by
  intro h N q L hq
  filter_upwards [eventually_ge_atTop 5,eventually_gt_atTop q,
    eventually_ge_atTop (1+3*(L+2)),eventually_ge_atTop (1+3*(N*q+1+2))]
      with p hp hqp hL hN
  intro _
  obtain ⟨M⟩ := Frame.nonempty p
  exact M.enhance hp (.cris h) hL hN hq (fun d => hqp.not_ge (Nat.le_of_dvd hq d))

end OAI.NumberTheory.Transcendence.Deep
