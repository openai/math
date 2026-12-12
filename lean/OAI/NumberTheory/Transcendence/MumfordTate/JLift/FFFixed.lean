module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFPeriod

/-!
# Algebraic constants and cyclic constants

* Any common source injecting into BD and L admits only unramified
  algebraic constants, even in its fraction field. In particular, BC has
  no more than the expected algebraic constants.
* Period-one endpoint equalizer.
* For longer cycles use elementary symmetric functions to deduce
  algebraicity.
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

lemma field_unram {U : IntermediateField ℚ_[p] (Qpbar p)} (f : U →ₐ[ℚ_[p]] M.L) :
    U ≤ K := by
  refine unramNorm_iff.mp fun x hx => ?_
  obtain ⟨q,hq⟩ := norm_rat_alg p (Algebra.IsAlgebraic.isAlgebraic x) hx
  have he := (M.has_pivot ((map_ne_zero_iff _ f.injective).mpr hx)).rat
    (((isometry_algHom f).norm_map_of_map_zero (map_zero _) x).trans hq)
  exact ⟨-M.pivot (f x),by rw [hq,he,← Real.rpow_intCast]; congr 1⟩

lemma common_unram {S : Type*} [CommRing S] [IsDomain S] [Algebra ℚ_[p] S]
    (i : S →ₐ[ℚ_[p]] BD p) (j : S →ₐ[ℚ_[p]] M.L)
    (hi : Function.Injective i) (hj : Function.Injective j) (x : Qpbar p)
    (a b : S) (h : algebraMap (Qpbar p) _ x = i a / i b) : x ∈ K := by
  let i' : FractionRing S →ₐ[ℚ_[p]] BD p := IsFractionRing.liftAlgHom hi
  let j' : FractionRing S →ₐ[ℚ_[p]] M.L := IsFractionRing.liftAlgHom hj
  let k := IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) (BD p)
  let U := i'.fieldRange.comap k
  let r := (k.comp U.val).codRestrict i'.range (fun y => y.prop)
  apply M.field_unram (j'.comp ((AlgEquiv.ofInjectiveField i').symm.toAlgHom.comp r))
  have e y : i' (algebraMap S _ y) = i y :=
    IsFractionRing.lift_algebraMap (g:=i.toRingHom) hi y
  refine ⟨algebraMap S _ a / algebraMap S _ b, ?_⟩
  change i' _ = algebraMap (Qpbar p) _ x
  rw [map_div₀,e,e,h]

lemma bc_embedding (f : C →ₐ[ℚ_[p]] M.L) (hf : Function.Injective f) :
    ∃ g : BC p →ₐ[ℚ_[p]] M.L, Function.Injective g ∧ ∀ x, g (BC.inc x) = f x := by
  let e := eps p
  have ht : BT.t e ⊤ ≠ 0 :=
    fun h => BD.t_ne e (by rw [← BT.toBD_t,h,map_zero])
  have hu := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hf).mpr ht)
  let g := (BC.inversion e).liftAlg f hu
  have h x : g (BC.inc x) = f x := (BC.inversion e).liftAlg_of ..
  exact ⟨g,(BC.inversion e).inj_of_base _ (fun x => by rw [h,map_eq_zero_iff _ hf]; exact id),h⟩

include M in
lemma bc_fixed (x : Qpbar p) (a b : BD p) (ha : a ∈ BC p) (hb : b ∈ BC p) (nb : b ≠ 0)
    (e : algebraMap (Qpbar p) _ x * b = a) : x ∈ K := by
  obtain ⟨g,hg,_⟩ := M.bc_embedding (M.lo.comp M.shift) (M.lo_injective.comp M.shift_injective)
  exact M.common_unram (BC p).val g Subtype.val_injective hg x ⟨a,ha⟩ ⟨b,hb⟩
    ((eq_div_iff nb).mpr e)

/-! ## Period-one equalizer -/

open IsLocalRing

private lemma finite_field {y : M.L} (h : Close y (y^p)) :
    ∃ n : ℕ, Close y n := by
  have hp := (primeFacts p).1
  have he : ‖y‖ = 1 := by
    have e := h.eq
    have hp1 := hp.one_lt
    have g : ‖y‖ ^ (p-1) = 1 ^ (p-1) := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr h.ne)
      rw [← pow_succ,Nat.sub_add_cancel hp1.le,one_pow,one_mul, ← norm_pow, ← e]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : p-1 ≠ 0)).mp g
  let x : integers M.L := ⟨y,he.le⟩
  let z := residue _ x
  have := charP_res p M.L
  let b := ZMod.castHom (dvd_refl p) (res M.L)
  have hz : z ∈ b.fieldRange := by
    apply (bot_le : ⊥ ≤ b.fieldRange)
    refine (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ?_
    unfold z
    rw [← map_pow,eq_comm,residue_eq_iff_norm]
    exact h.trans_eq he
  obtain ⟨n,hn⟩ := hz
  refine ⟨n.val,?_⟩
  rw [Close,he]
  change ‖x - (n.val : integers M.L)‖ < 1
  rw [← residue_eq_iff_norm,map_natCast, ← map_natCast b,ZMod.natCast_zmod_val,hn]

private lemma close_constant {x} (hx : M.hi x = M.lo x) (nx : x ≠ 0) :
    ∃ c, Close (M.lo x) (algebraMap ℚ_[p] _ c) := by
  obtain ⟨a,_,l,r⟩ := M.leading_unit nx (by rw [width,hx,sub_self])
  let k := M.pivot (M.lo x)
  rw [lo_mon] at l
  rw [hx,hi_mon,lo_mon,map_pow,map_pow] at r
  have np := zpow_ne_zero k M.p_ne
  obtain ⟨n,hn⟩ := M.finite_field (y:=M.lo (M.teich a)) (by
    have h := (Close.refl (inv_ne_zero np)).mul (l.symm.trans r)
    rwa [inv_mul_cancel_left₀ np,inv_mul_cancel_left₀ np] at h)
  exact ⟨pc p k * n, by rw [map_mul,pc_alg,map_natCast]; exact l.trans ((Close.refl np).mul hn)⟩

lemma equalizer (x) (hx : M.hi x = M.lo x) :
    ∃ c, x = algebraMap ℚ_[p] _ c := by
  let f := algebraMap ℚ_[p] M.L
  obtain ⟨c,_,hc⟩ := (isCompact_closedBall (0 : ℚ_[p]) ‖M.lo x‖).exists_isMinOn
    ⟨0,Metric.mem_closedBall.mpr (by simp)⟩
    (f:=fun c => ‖M.lo x - f c‖)
    (continuous_const.sub (continuous_algebraMap ..)).norm.continuousOn
  have b : ‖M.lo x - f c‖ ≤ ‖M.lo x‖ := by
    simpa using hc (show 0 ∈ _ from Metric.mem_closedBall.mpr (by simp))
  refine ⟨c, ?_⟩
  by_contra h
  obtain ⟨d,e⟩ := M.close_constant
    (by rw [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,hx]) (sub_ne_zero.mpr h)
  rw [map_sub,AlgHom.commutes,Close,sub_sub,← map_add] at e
  apply e.not_ge
  refine hc (Metric.mem_closedBall.mpr ?_)
  rw [dist_zero_right, ← norm_algebraMap' M.L]
  exact bound_move (e.le.trans b) le_rfl

open Polynomial

lemma constant_integral {h : ℕ} [NeZero h] (x : ZMod h → M.A)
    (hx : ∀ i, M.hi (x i) = M.lo (x (i+1))) (i) :
    IsIntegral ℚ_[p] (x i) := by
  let P := ∏ j, (X - Polynomial.C (x j))
  have e : P.map M.hi.toRingHom = P.map M.lo.toRingHom := by
    simp only [P,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,hx]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod h)) (fun j => X - Polynomial.C (M.lo (x j)))
  obtain ⟨Q,hQ⟩ : P ∈ lifts (algebraMap ℚ_[p] M.A) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have he := congrArg (fun q => q.coeff n) e
    simp only [coeff_map] at he
    obtain ⟨c,hc⟩ := M.equalizer _ he
    exact ⟨c,hc.symm⟩
  change Q.map _ = P at hQ
  refine ⟨Q, (monic_map_iff (f:=algebraMap ℚ_[p] M.A)).mp (by
    rw [hQ]; exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)), ?_⟩
  rw [← eval_map,hQ]
  unfold P; rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma constant {h : ℕ} [NeZero h] (x : ZMod h → M.A)
    (hx : ∀ i, M.hi (x i) = M.lo (x (i+1))) (i) :
    ∃ c, x i = M.scalar c := by
  let a : integralClosure (Qpbar p) (BD p) :=
    ⟨M.bd (x i), ((M.constant_integral x hx i).map M.bd).tower_top⟩
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=Qpbar p)).2 a
  have e : algebraMap (Qpbar p) _ c = M.bd (x i) := congrArg Subtype.val hc
  have h := M.common_unram M.bd M.lo M.bd_injective M.lo_injective c (x i) 1 (by
    rw [map_one,div_one,e])
  exact ⟨⟨c,h⟩,M.bd_injective (by rw [bd_scalar]; exact e.symm)⟩

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
