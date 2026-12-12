module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate
public import OAI.NumberTheory.Transcendence.Deep.N.Jet

/-!
# The concrete period window

Specialization of the truncated period package `N.Window` to BT
of the Gauss point. Includes rational truncated-log identity,
symbol bound uniform in Cyclo, and notation bridge for `N.Pair`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local

variable {p : ℕ} [Fact p.Prime] {L : ℕ∞} {l : ℕ}

section Rational

variable {R S : Type*} [CommRing R] [CommRing S]

theorem pmLog_rational [Algebra ℚ S] (f : R →+* S) {I : Ideal R}
    (d : DividedPowers I) {x : R} (hx : x ∈ I) (n : ℕ) :
    f (pmLog d n x) =
      ∑ i ∈ Finset.range (n+1), ((-1:ℚ)^(i+1)/i) • f x ^ i := by
  rw [pmLog, map_sum, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, ← map_pow]
  rw [← d.factorial_mul_dpow_eq_pow hx]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  have h : (-1:ℚ)^(i+1+1)/(i+1:ℕ) * ((i+1).factorial:ℚ) =
      (-1)^i * i.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity),
      pow_succ, pow_succ]
    ring
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast]
    using congrArg (algebraMap ℚ S) h.symm

variable [FontaineBase p R]

theorem BT.t_rational [NeZero l] (e : Cyclo p R) :
    BT.t e l = ∑ i ∈ Finset.range l, ((-1:ℚ)^(i+1)/i) •
      (BT.of l (Ainf.ε e 0) - 1)^i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
  rw [← inc_t, PD.t_eq_pmLog e (k := n) le_rfl]
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_one, inc_of] using
    pmLog_rational inc.toRingHom (PD.dp _ _ _ _) (PD.ε_mem ↑(n+1) ⊤ e) n

end Rational

namespace RootSeq

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Variant of shift defeq identity at zero. -/
def stepBack (v : RootSeq p R) (n : ℕ) : RootSeq p R where
  z k := v.z (k+n)
  compat k := by rw [Nat.add_right_comm,v.compat]

omit [Fact p.Prime] in
theorem pow_stepBack (v : RootSeq p R) (n) :
    v.stepBack (n+1) ^ p = v.stepBack n :=
  ext fun _ ↦ v.compat _

variable [FontaineBase p R] [FontaineBase p S]

def ray (v : RootSeq p R) (L : ℕ∞) (n : ℕ) : BT p R L :=
  BT.inc ((v.stepBack n).teich L ⊤)

theorem ray_pow (v : RootSeq p R) (n) : v.ray L (n+1) ^ p = v.ray L n := by
  rw [ray, ← map_pow, ← teich_pow,pow_stepBack]; rfl

theorem norm_ray (v : RootSeq p R) (n) : ‖v.ray L n‖ ≤ 1 :=
  BT.norm_inc_le _

theorem map_ray (v : RootSeq p R) (f : R →+* S) (n) :
    BT.map p L f (v.ray L n) = (v.map f).ray L n := by
  rw [ray, BT.map_inc, map_teich]
  rfl

end RootSeq

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [IsAlgClosed K] [CompleteSpace K]

theorem RootSeq.θ_ray (v : RootSeq p (integers K)) (hl : 0 < L) (n : ℕ) :
    BT.θ hl (v.ray L n) = (v.z n : K) := by
  rw [ray,BT.θ_def,BT.theta_inc,θ_teich,PA.fieldIso_of_of]
  simp [stepBack]

omit [IsAlgClosed K] [CompleteSpace K] in
theorem Cyclo.norm_first_ge (e : Cyclo p (integers K)) :
    ‖(p : ℚ_[p])‖ ≤ ‖(e.z 1 : K) - 1‖ := by
  rw [← norm_algebraMap' K, map_natCast]
  exact dvd_iff_norm_le.mp e.sub_dvd

theorem BT.symbol_estimate (hl : 0 < (l : ℕ∞)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (e : Cyclo p (integers K)) (i : ℕ), i < l →
      ∀ a, ‖θ hl a‖ ≤ C * ‖t e l ^ i * a‖ := by
  let b (i : ℕ) := ‖(p : ℚ_[p])‖ ^ i * ‖(i.factorial : ℚ_[p])‖
  obtain ⟨c,hc⟩ := (Set.finite_range fun i : Fin l ↦ (b i)⁻¹).bddAbove
  refine ⟨max 1 c, le_max_left .., fun e i hi a ↦ ?_⟩
  have hp : 0 < b i := mul_pos (pow_pos (norm_pos_iff.mpr (NeZero.ne _)) _)
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr i.factorial_ne_zero))
  have he : (b i)⁻¹ ≤ c := hc ⟨⟨i,hi⟩,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.trans (le_max_right ..)) (norm_nonneg _))
  rw [le_inv_mul_iff₀ hp, mul_comm]
  have hmem : t e l ^ i * a - a * t e l ^ i ∈ fil p _ l (i+1) := by
    rw [mul_comm, sub_self]; exact zero_mem _
  refine le_trans ?_ (leading_bound e hl (by exact_mod_cast hi) hmem)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) e.norm_first_ge _) (norm_nonneg _)) (norm_nonneg _)

end Field

namespace N
open PX

theorem gal_isometry (g : localGal p) : Isometry g.val.toAlgHom.toRingHom :=
  AddMonoidHomClass.isometry_of_norm _ (gal_norm g)

namespace Pair

def make (xs : XRoot p) (e : Cyclo p (C p)) : Pair p where
  x := xs.z
  z := e.z
  xzero := xs.init
  prim := e.primitive_of_ne (NeZero.ne _)
  xsucc := xs.z_next
  zsucc := e.compat

variable (w : Pair p)

def roots : XRoot p := ⟨⟨w.x,w.xsucc⟩,w.xzero⟩

def cyclo : Cyclo p (C p) where
  z := w.z
  start := by simpa using w.zpow 0
  compat := w.zsucc
  primitive := (show IsPrimitiveRoot _ p from by simpa using w.prim 1).geom_sum_eq_zero
    (prime p).one_lt

@[simp] theorem roots_z (n) : w.roots.z n = w.x n := rfl
@[simp] theorem cyclo_z (n) : w.cyclo.z n = w.z n := rfl

@[simp] theorem make_roots_cyclo : make w.roots w.cyclo = w := rfl

@[simp] theorem roots_make (xs : XRoot p) (e : Cyclo p (C p)) :
    (make xs e).roots = xs := rfl

@[simp] theorem cyclo_make (xs : XRoot p) (e : Cyclo p (C p)) :
    (make xs e).cyclo = e := rfl

theorem roots_turn (g : localGal p) :
    (w.turn g).roots =
      w.roots.map g.val.toAlgHom.toRingHom (g.val.commutes (Xk p)) := rfl

theorem cyclo_turn (g : localGal p) :
    (w.turn g).cyclo = w.cyclo.map g.val.toAlgHom.toRingHom := rfl

end Pair
end N

namespace PX
open N

theorem norm_bt_action (g : localGal p) (a : BT p (integers (C p)) L) :
    ‖BT.map p L (mapInt _ (gal_isometry g)) a‖ = ‖a‖ := by
  have h := BT.norm_map (mapInt _ (gal_isometry (g⁻¹)))
    (BT.map p L (mapInt _ (gal_isometry g)) a)
  have e : (mapInt _ (gal_isometry (g⁻¹))).comp
      (mapInt _ (gal_isometry g)) = RingHom.id _ :=
    RingHom.ext fun _ ↦ Subtype.ext (g.val.symm_apply_apply _)
  rw [← BT.map_comp, e, BT.map_id] at h
  exact le_antisymm (BT.norm_map ..) h

local notation "O" => integers (C p)

variable (p l) in
abbrev window [NeZero l] : Window p l where
  R := BTGauss p l
  θ := (BTGauss.θ p l).toRingHom
  tx w := (w.roots.restrict O (Xc_mem p)).ray l
  tz w i := BT.of l (Ainf.ε (w.cyclo.valuationRestriction O) i)
  t w := w.cyclo.t O l
  bound := BT.norm_θ _
  onto x hx := ((BT.θ_ball _ x).mp hx).imp fun _ h ↦ h.symm
  nil := BT.ker_θ_pow _
  ker w := BT.θ_zero_iff _ (w.cyclo.valuationRestriction O)
  symbol := (BT.symbol_estimate (p := p) (K := C p)
    (show 0 < (l : ℕ∞) by exact_mod_cast NeZero.pos l)).imp fun _ h ↦
    ⟨h.1, fun w ↦ h.2 (w.cyclo.valuationRestriction O)⟩
  norm_tx _ _ := RootSeq.norm_ray ..
  norm_tz _ _ := BT.norm_of_le ..
  norm_t _ := BT.norm_t_le ..
  θ_tx _ _ := RootSeq.θ_ray ..
  θ_tz _ _ := BT.θ_ε ..
  tx_succ _ _ := RootSeq.ray_pow ..
  tz_succ _ _ := by rw [← map_pow, Ainf.ε_next]
  formula _ := BT.t_rational ..
  act g := (BT.map p l (mapInt _ (gal_isometry g))).toRingHom
  norm_act := norm_bt_action
  θ_act _ _ := BT.θ_map ..
  act_tx g w i := RootSeq.map_ray _ (mapInt _ (gal_isometry g)) _
  act_t g w := w.cyclo.map_t _ _ (coe_mapInt _ (gal_isometry g))

variable (l) [NeZero l]

theorem window_tx_zero (w : Pair p) :
    (window p l).tx w 0 = w.roots.valueBT l := rfl

theorem window_t (w : Pair p) :
    (window p l).t w = w.cyclo.t O l := rfl

theorem window_act (g : localGal p) (a : BTGauss p l) :
    (window p l).act g a = BT.map p l (mapInt _ (gal_isometry g)) a := rfl

theorem window_θ (a : BTGauss p l) :
    (window p l).θ a = BTGauss.θ p l a := rfl

end PX
end OAI.NumberTheory.Transcendence.Deep
