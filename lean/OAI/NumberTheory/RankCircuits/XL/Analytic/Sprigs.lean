module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Tips

/-!
# Cusp packets

Use a coordinate difference on a pair T,T+A, where T varies over a
basis at high level with both vectors having offset one, and A
is from the base level with offset zero. At other cusps over the same
base cusp the offset may increase. The tests detect precisely this
drop, confining the stabilizer.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {b N : ℕ}

lemma spanZ_one (h : 3 ≤ N) : spanZ (1 : ZMod N) = 1 := by
  have : NeZero N := ⟨by omega⟩
  have hv : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one,ZMod.val_natCast_of_lt (by omega)]
  have n := (spanZ_eq_zero _).not.mpr (one_mod h)
  rw [spanZ,hv] at *
  omega

lemma pm_one [NeZero N] {x : ZMod N} (h : spanZ x = 1) : x = 1 ∨ x = -1 := by
  unfold spanZ at h
  rcases min_choice x.val (-x).val with e|e
  · left
    rw [← Nat.cast_one,← h,e,ZMod.natCast_zmod_val]
  · right
    rw [← Nat.cast_one,← h,e,ZMod.natCast_zmod_val,neg_neg]

lemma notch_pos (N) : 0 < notch N := Real.exp_pos _

variable [NeZero b] [NeZero N]

lemma notch_step (d : b ∣ N) : notch N ^ (N/b) = notch b := by
  rw [notch,notch,← Real.exp_nat_mul,Nat.cast_div d (by simp [NeZero.ne])]
  congr 1
  field_simp [NeZero.ne]

lemma down_sg (d : b ∣ N) (u : SG) :
    GL2.map (down d) (sg (ZMod N) u) = sg (ZMod b) u := by
  rw [← res_sgK,down_res,res_sgK]

lemma still_east {u : SG} (hu : Still b u) (d : b ∣ N) :
    (spin (sg (ZMod N) u) (hoist d (east b))).2 = 0 := by
  rw [spin_hoist,down_sg,hoist_snd,spin_snd,hu]
  simp [east]

lemma still_span {u : SG} (hu : Still b u) (hb : Pedestal b)
    (d : b ∣ N) {T : Col N} (hT : T.2 = 1) :
    1 ≤ spanZ (spin (sg _ u) T).2 := by
  have f : down d (spin (sg _ u) T).2 = (sg (ZMod b) u).d := by
    rw [← lower_snd,lower_spin,down_sg,spin_snd,hu,lower_snd,hT,map_one]
    simp
  by_contra! h
  rw [Nat.lt_one_iff,spanZ_eq_zero] at h
  rw [h,map_zero] at f
  rcases (hu.diag hb).2 with e|e
  · exact one_mod hb.large (f.trans e).symm
  · exact one_mod hb.large (neg_eq_zero.mp (f.trans e).symm)

lemma stout_test {q} (hb : Pedestal b) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) {T : Col N} (hT : T.2 = 1) :
    Pair q T (T + hoist d (east b)) := by
  have z : (hoist d (east b)).2 = 0 := map_zero (shuttle d)
  have f (P : Col N) (h : down d P.2 ≠ 0) : Stout q P :=
    .of_lower d hq (fun e => h (congrArg Prod.snd e))
  constructor
  · apply f; rw [hT,map_one]; exact one_mod hb.large
  · apply f; rw [Prod.snd_add,hT,z,add_zero,map_one]; exact one_mod hb.large
  · apply f; rw [Prod.snd_add,Prod.snd_add,hT,z,add_zero,map_add,map_one]
    exact double_mod hb.large
  · rw [← sub_sub,sub_self,zero_sub]
    exact (((apart_std hb.large).tame hq).left.lift d).neg

variable [Weighted] {v : AbsoluteValue ℂ ℝ} {q : Primes} {K : Subfield ℂ}

lemma sprig (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) {T : Col N} (hT : T.2 = 1) :
    ∃ F ∈ fiber N K, Bright F ∧ Flake v F ∧
      ∀ u, Still b u →
        far (sgAct u F) = (notch N ^ spanZ (spin (sg _ u) T).2)⁻¹ := by
  have h := stout_test hb hq d hT
  have s := ((apart_std hb.large).tame hq).lift d
  refine ⟨_, ratio_mem hK h.left.ne h.right.ne s.apart, bright_ratio h.apart s.apart,
    h.flake s hv, fun u hu => ?_⟩
  rw [sg_ratio u h.left.ne h.right.ne s.apart, far_ratio (h.apart.rotate _) (s.apart.rotate _),
    span2,span2,map_add,Prod.snd_add,still_east hu d,spanZ_zero,add_zero,min_self]
  simp

lemma rotate_flake {x} (h : Flake v x) (γ : SG) : Flake v (sgAct γ x) :=
  companion_rat _ _ ▸ h.smul _

variable {t : X} {γ δ : SG}

lemma sprig_riser (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) (ht : Bar b γ δ t)
    {T : Col N} (hT : T.2 = 1) :
    ∃ f R, R = f ^ (N/b) / t ∧ R ∈ full N ∧
      Riser v N K t (turn far δ) f R ∧
      ∀ u, turn far u t < 1 → 1 ≤ turn far u R →
        spanZ (spin (sg _ (u*δ⁻¹)) T).2 = 1 := by
  obtain ⟨F,hF,hbri,hf,profile⟩ := sprig hb hv hq d hK hT
  let f := sgAct δ⁻¹ F
  let R := f ^ (N/b) / t
  have tm := fiber_mono d le_rfl (ht.mem (hK.of_dvd d))
  have fm : f ∈ fiber N K := sgAct_fiber hK hF _
  have fl := rotate_flake hf δ⁻¹
  have rm : R ∈ fiber N K := div_mem (pow_mem fm _) tm
  have test (u : SG) (hu : turn far u t < 1) :
      turn far u f ≤ 1 ∧ turn far u R ≤ 1 ∧
        (turn far u R = 1 ↔ spanZ (spin (sg _ (u * δ⁻¹)) T).2 = 1) := by
    have s := ht.meets hu
    have e : turn far u t = (notch b)⁻¹ := by
      have h := s.preserves hb (sgAct_full ht.full δ)
      rwa [← sgAct_mul,inv_mul_cancel_right,ht.zero] at h
    unfold R f
    rw [map_div₀ (turn far u),e,map_pow,turn_apply,← sgAct_mul,profile _ s,
      inv_pow,pow_right_comm,notch_step d,inv_div_inv]
    have m := still_span s hb d hT
    generalize spanZ (spin (sg _ (u*δ⁻¹)) T).2 = n at m ⊢
    refine ⟨inv_le_one_of_one_le₀ (one_le_pow₀ (notch_gt N).le), ?_⟩
    have g := notch_gt b
    have p := pow_pos (notch_pos b) n
    rw [div_le_one p,div_eq_one_iff_eq p.ne']
    constructor
    · simpa only [pow_one] using (pow_right_strictMono₀ g).monotone m
    · rw [eq_comm, ← (pow_right_strictMono₀ g).injective.eq_iff (a := n),pow_one]
  refine ⟨f, R, rfl, rm.1, ⟨fm, fl, ?_, ?_⟩, fun u hu le₁ =>
    (test u hu).2.2.mp ((test u hu).2.1.antisymm le₁)⟩
  · intro w hw lt
    have c : Cusp w := by
      by_contra hc
      exact lt.ne (ht.inside hw hc)
    obtain ⟨u,e⟩ := agree_cusp N hw c
    obtain ⟨l,r,_⟩ := test u ((e.lt tm.1).mp lt)
    exact ⟨(e fm.1).mpr l, (e rm.1).mpr r⟩
  · have g := hb.large.trans (Nat.le_of_dvd (NeZero.pos N) d)
    have e : turn far δ R = 1 :=
      (test δ ht.zero_lt).2.2.mpr (by
        rw [mul_inv_cancel,map_one,spin_one,hT,spanZ_one g])
    have br : Bright R := ((hbri.rotate _).pow _).div ht.toBright
    refine ⟨wickLead (sgAct δ R),wickLead_mem (sgAct_fiber hK rm _).2,?_,?_⟩
    · rw [← (br.rotate δ).gauss hv.nonarch]
      unfold R
      rw [map_div₀,map_pow,map_div₀,map_pow,ht.gauss_turn hv hq,
        (rotate_flake fl δ).gauss,one_pow,div_one]
    · rw [turn_apply,map_sub (sgAct δ),sg_const]
      exact wickLead_res e

omit [Weighted] [NeZero b] in
lemma choose_test (hb : Pedestal b) (d : b ∣ N) (g : GL2 (ZMod N)) (hd : g.det = 1)
    (hk : GL2.map (down d) g = 1) :
    ∃ T : Col N, T.2 = 1 ∧ (spanZ (spin g T).2 = 1 → ∃ x, g = GL2.upper x) := by
  have sign (T : Col N) (hT : T.2 = 1) (h : spanZ (spin g T).2 = 1) :
      (spin g T).2 = 1 := by
    have e : down d (spin g T).2 = 1 := by
      rw [← lower_snd,lower_spin,hk,spin_one,lower_snd,hT,map_one]
    apply (pm_one h).resolve_right
    intro hs
    rw [hs,map_neg,map_one] at e
    exact double_mod hb.large (eq_neg_iff_add_eq_zero.mp e.symm)
  by_cases h : spanZ (spin g (north N)).2 = 1
  swap
  · exact ⟨north N,rfl,fun e => (h e).elim⟩
  refine ⟨both N,rfl,fun h' => ?_⟩
  have e := sign (north N) rfl h
  have e' := sign (both N) rfl h'
  simp only [spin_snd,north,both,mul_zero,mul_one,zero_add] at e e'
  have z : g.c = 0 := by rw [e] at e'; simpa using e'
  refine ⟨g.b,GL2.ext ?_ rfl z e⟩
  have t := congrArg Units.val hd
  rwa [GL2.val_det,e,z,mul_zero,mul_one,sub_zero] at t

lemma packet (hb : Pedestal b) (hv : Reduces v q) (hq : ¬ q.val ∣ b)
    (d : b ∣ N) (hK : HasRoots K N) (hedge : Edge b t) :
    ∃ w k₀, Sprue v b N K t w k₀ := by
  obtain ⟨γ,δ,ht⟩ := edge_bar hb hedge
  refine ⟨turn far δ,sgK δ,turn_place far_place δ,ht.zero_lt,det_sgK δ,?_⟩
  intro a ha k e hk
  have hd : KA.det k = 1 := by rw [← dpos_ig,← e,a.eqn,ha,map_one]
  obtain ⟨T,hT,h⟩ := choose_test hb d (KA.res N (sgK δ * k * (sgK δ)⁻¹)) (by
    rw [KA.det_res,map_mul KA.det,map_mul KA.det,map_inv KA.det,hd,
      mul_one,mul_inv_cancel,map_one]) (by
    rw [down_res,map_mul,map_mul,map_inv,(Level.mem_full ..).mp hk,
      mul_one,mul_inv_cancel])
  obtain ⟨f,R,r,m,ri,test⟩ := sprig_riser hb hv hq d hK ht hT
  refine ⟨f,R,r,ri,fun le => h ?_⟩
  obtain ⟨u,hu⟩ := exists_sgK_res hd N
  have model (x) (hx : x ∈ full N) :
      turn far δ (a • x) = turn far (δ*u) x := by
    rw [turn_apply,turn_apply,companion_beam ha,e,beam_sg hd hx hu,sgAct_mul]
  have ht' : a • t = t := full_fixed ht.full ((Level.mem_ga ..).mpr ⟨k,hk,e.symm⟩) ha
  have lt : turn far (δ*u) t < 1 := by
    rw [← model t (full_mono d ht.full),ht']
    exact ht.zero_lt
  rw [model R m] at le
  rw [map_mul,map_mul,← hu,← map_mul,← map_mul,← map_mul,← map_inv,← map_mul,res_sgK]
  exact test _ lt le

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
