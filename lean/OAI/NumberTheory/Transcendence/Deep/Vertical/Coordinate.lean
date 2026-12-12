module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.BTGauss
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Pole
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Norm
public import OAI.NumberTheory.Transcendence.Deep.RZ.Elementary
import OAI.NumberTheory.Transcendence.Deep.Vertical.PDDetection
import OAI.NumberTheory.Transcendence.Deep.N.Window

/-!
# Vertical coordinate and Disc

* Isometric evaluation `XRoot.eval` of the Gauss field on the lifted coordinate.
* `PX.disc` and `PX.disc_jump`: the probe function construction satisfies
  the axioms of discs, in particular negative jumps (using RZ constancy).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local

variable {p : ℕ} [Fact p.Prime] {L : ℕ∞} {l : ℕ}

namespace Cyclo

theorem integral_eq {A : Type*} [NormedField A] [IsUltrametricDist A]
    (e : Cyclo p A) : e.integral = e.valuationRestriction (integers A) :=
  ext fun n ↦ Subtype.ext (e.integral_z n)

end Cyclo

namespace BT

variable {R : Type*} [CommRing R] [FontaineBase p R]

theorem norm_extra_digit (x : BT p R L) (n : ℕ) :
    ‖x‖ < ‖(p : ℚ_[p])‖ ^ n ↔ ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ (n+1) := by
  obtain ⟨a,_,_,ha⟩ := norm_exists x
  rw [ha, Padic.norm_p, inv_pow, inv_pow, ← zpow_natCast, ← zpow_neg,
    Padic.norm_lt_pow_iff_norm_le_pow_sub_one,
    show -(n : ℤ)-1 = -((n+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] [IsAlgClosed K]
  [NormedField E] [IsUltrametricDist E] [NormedAlgebra ℚ_[p] E]
  [CompleteSpace E] [IsAlgClosed E]

theorem θ_map (hl : 0 < L) (f : K →+* E) (hf : Isometry f)
    (x : BT p (integers K) L) :
    θ hl (map p L (mapInt f hf) x) = f (θ hl x) := by
  rw [θ_def, theta_map, θ_def]
  exact PA.fieldIso_map (mapInt f hf) f (coe_mapInt f hf) _

theorem θ_zero_iff (hl : 0 < (l : ℕ∞)) (e : Cyclo p (integers K))
    (x : BT p (integers K) l) :
    θ hl x = 0 ↔ t e l ∣ x := by
  rw [θ_zero, ← dvd_t_fil e, pow_one]

theorem ker_θ_pow (hl : 0 < (l : ℕ∞)) :
    (RingHom.ker (θ (p := p) (K := K) hl)) ^ l = ⊥ := by
  obtain ⟨e⟩ : Nonempty (Cyclo p (integers K)) := FontaineBase.cyclo
  have h : RingHom.ker (θ hl) = Ideal.span {t e l} :=
    Ideal.ext fun _ ↦ (θ_zero_iff hl e _).trans Ideal.mem_span_singleton.symm
  rw [h, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
  exact (mem_fil_end le_rfl _).mp (t_pow_fil ..)

theorem nil_θ {hl : 0 < (l : ℕ∞)} (x : BT p (integers K) l)
    (h : θ hl x = 0) : x ^ l = 0 := by
  have hx := Ideal.pow_mem_pow (RingHom.mem_ker.mpr h) l
  rwa [ker_θ_pow, Ideal.mem_bot] at hx

/-- Enable the norm-one instance on BT. -/
instance [NeZero l] : Nontrivial (BT p (integers K) (l : ℕ∞)) :=
  θ_nontrivial (by exact_mod_cast NeZero.pos l)

end BT

namespace RootsOf

theorem norm_teich {K : Type*} [Field K]
    {V : ValuationSubring K} [FontaineBase p V]
    {x : K} (xs : RootsOf p x) (hx : x ∈ V) :
    ‖xs.teich V hx L‖ ≤ 1 :=
  BT.norm_inc_le _

theorem norm_teich_sub {K : Type*} [Field K]
    {V : ValuationSubring K} [FontaineBase p V]
    {x : K} (hx : x ∈ V) {xs ys : RootsOf p x}
    {n : ℕ} (hz : xs.z n = ys.z n) :
    ‖xs.teich V hx L - ys.teich V hx L‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
  rw [teich, teich, ← map_sub, BT.norm_dvd]
  exact RootSeq.dvd_teich_sub (Subtype.ext hz)

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] [IsAlgClosed K]

theorem θ_teich {x : K} (xs : RootsOf p x) (hx : x ∈ integers K) (hl : 0 < L) :
    BT.θ hl (xs.teich (integers K) hx L) = x := by
  rw [BT.θ_def, theta_teich, PA.fieldIso_of_of]

end RootsOf

namespace PX

abbrev BTGauss.θ (p l : ℕ) [Fact p.Prime] [NeZero l] :
    BTGauss p l →ₐ[ℚ_[p]] C p :=
  BT.θ (by exact_mod_cast NeZero.pos l)

namespace XRoot

variable (xs : XRoot p) (l : ℕ)

theorem norm_valueBT_le : ‖xs.valueBT l‖ ≤ 1 := xs.norm_teich _

theorem norm_invBT_le : ‖xs.invBT l‖ ≤ 1 := xs.inv.norm_teich _

variable [NeZero l]

theorem θ_valueBT : BTGauss.θ p l (xs.valueBT l) = Xc p := xs.θ_teich ..

private theorem exists_eval : ∃ φ : K p →+* BTGauss p l,
    (∀ a, ‖φ a‖ = ‖a‖) ∧ φ (Xk p) = xs.valueBT l ∧
      ∀ a, BTGauss.θ p l (φ a) = algebraMap (K p) (C p) a := by
  refine exists_evalK (BTGauss.θ p l).toRingHom ?_ _ (xs.norm_valueBT_le l) (xs.θ_valueBT l)
  exact N.unitLift _ (BT.norm_θ _) (fun x hx ↦
    ((BT.θ_ball _ _).mp hx).imp fun _ h ↦ h.symm)
    (fun x hx ↦ ⟨_,BT.nil_θ x hx⟩)

/-- Isometric Gauss evaluation in period ring via lifted coordinate. -/
@[no_expose] def eval : K p →+* BTGauss p l :=
  (exists_eval xs l).choose

theorem norm_eval (a : K p) : ‖xs.eval l a‖ = ‖a‖ :=
  (exists_eval xs l).choose_spec.1 a

theorem continuous_eval : Continuous (xs.eval l) :=
  (AddMonoidHomClass.isometry_of_norm _ (xs.norm_eval l)).continuous

theorem eval_Xk : xs.eval l (Xk p) = xs.valueBT l :=
  (exists_eval xs l).choose_spec.2.1

theorem θ_eval (a : K p) :
    BTGauss.θ p l (xs.eval l a) = algebraMap (K p) (C p) a :=
  (exists_eval xs l).choose_spec.2.2 a

theorem eval_qp (c : ℚ_[p]) :
    xs.eval l (algebraMap ℚ_[p] (K p) c) =
      algebraMap ℚ_[p] (BTGauss p l) c := by
  let f := (xs.eval l).comp (algebraMap ℚ_[p] (K p))
  let g := algebraMap ℚ_[p] (BTGauss p l)
  have hh : Continuous f :=
    (xs.continuous_eval l).comp (continuous_algebraMap _ _)
  exact (Padic.denseRange_ratCast p).induction_on (p := fun c ↦ f c = g c) c
    (isClosed_eq hh (continuous_algebraMap _ _))
    (fun q ↦ DFunLike.congr_fun
      (Subsingleton.elim (f.comp (Rat.castHom _)) (g.comp (Rat.castHom _))) q)

theorem map_eval (f : C p →+* C p) (hf : Isometry f)
    (h : f (Xc p) = Xc p) (a : K p) :
    BT.map p l (mapInt f hf) (xs.eval l a) = XRoot.eval (xs.map f h) l a :=
  DFunLike.congr_fun (K_ext p (f := (BT.map p l _).toRingHom.comp (xs.eval l))
    ((BT.continuous_map _).comp (xs.continuous_eval l))
    (continuous_eval ..) (by
      rw [RingHom.comp_apply, eval_Xk, eval_Xk]
      exact xs.map_valueBT l f hf h)) a

theorem lower_eval {l' : ℕ} [NeZero l'] (h : (l' : ℕ∞) ≤ l) (a : K p) :
    BT.lower h (xs.eval l a) = xs.eval l' a :=
  DFunLike.congr_fun (K_ext p (f := (BT.lower h).toRingHom.comp (xs.eval l))
    ((BT.continuous_lower _).comp (xs.continuous_eval l))
    (continuous_eval ..) (by
      rw [RingHom.comp_apply, eval_Xk, eval_Xk]
      exact xs.lower_valueBT h)) a

variable {xs}

theorem eval_lip {ys : XRoot p} {n : ℕ} (hz : xs.z n = ys.z n) (a : K p) :
    ‖xs.eval l a - ys.eval l a‖ ≤ ‖a‖ / (p : ℝ)^n := by
  refine (norm_evalK_sub_le _ _ (xs.norm_eval l) (ys.norm_eval l) a).trans ?_
  rw [div_eq_mul_inv, eval_Xk, eval_Xk]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← inv_pow, ← Padic.norm_p]
  exact RootsOf.norm_teich_sub _ hz

end XRoot

open Side RZ
variable [NeZero l]

theorem Side.lifting (d : Side) (a : D) (ha : a ∈ regular d.disc) :
    ∃ f ∈ d.functions p l, ∀ σ : Probe p, BTGauss.θ p l (f σ) = σ a := by
  obtain ⟨xs⟩ : Nonempty (RootsOf p a) := inferInstance
  have hx (σ : Probe p) : a ∈ σ.point.ring := ha _ (d.probe_mem σ)
  refine ⟨fun σ ↦ BT.map p l σ.int (xs.teich σ.point.ring (hx σ) l),
    mem_teich xs ha (fun _ ↦ rfl), fun σ ↦ ?_⟩
  beta_reduce
  have hy : σ a ∈ integers (C p) := hx σ
  rw [xs.map_teich σ.int σ.toRingHom σ.int_apply rfl _ hy]
  exact RootsOf.θ_teich ..

variable (l) (xs : RootsOf p Xd)

/-- Probe-function disc pair with coordinate from the chosen roots. -/
def disc : Disc p l (BTGauss p l) where
  θ := (BTGauss.θ p l).toRingHom
  nil := BT.nil_θ
  left := left.functions p l
  right := right.functions p l
  x σ := (σ.roots xs).valueBT l
  y σ := (σ.roots xs).invBT l
  mul := funext fun σ ↦ (σ.roots xs).mul_invBT l
  θ_x σ := (σ.roots xs).θ_valueBT l
  x_left := valueBT_mem xs
  y_right := invBT_mem xs
  lift_left := lifting left
  lift_right := lifting right

theorem disc_x (σ : Probe p) : (disc l xs).x σ = (σ.roots xs).valueBT l := rfl

theorem disc_y (σ : Probe p) : (disc l xs).y σ = (σ.roots xs).invBT l := rfl

theorem disc_qp (c : ℚ_[p]) (j : Polynomial ℚ) (b : ℕ) :
    (disc l xs).Pole j b (fun _ ↦ algebraMap _ _ c) :=
  Disc.growth_of (left.qp_mem c) (right.qp_mem c)

theorem disc_t (e : Cyclo p D) (j : Polynomial ℚ) (b : ℕ) :
    (disc l xs).Pole j b (fun σ ↦ (σ.cyclo e).t (integers (C p)) l) :=
  Disc.growth_of (left.t_mem e) (right.t_mem e)

class Jumps : Prop where
  jump {p : ℕ} [Fact p.Prime] (l : ℕ) [NeZero l] (xs : RootsOf p Xd) : (disc l xs).Jump

theorem disc_jump [Jumps] : (disc l xs).Jump :=
  Jumps.jump l xs

variable {l}

omit [NeZero l] in
private theorem test (σ : Probe p) (a : PD p σ.point.ring l ⊤) (n : ℕ) :
    ‖BT.map p l σ.int (BT.inc a)‖ ≤ ‖(p : ℚ_[p])‖ ^ n ↔ PD.proj n a = 0 := by
  rw [BT.map_inc, BT.norm_dvd, ← PD.proj_zero, PD.proj, PD.lower_map]
  exact map_eq_zero_iff _ (σ.pd_injective n)

variable {s t : Probe p → BTGauss p l}

set_option backward.isDefEq.respectTransparency false in
private theorem jump_digit (H : Elementary)
    (hs : s ∈ left.whole p l) (ht : t ∈ right.whole p l)
    (n : ℕ) (h : ∀ σ, ‖(disc l xs).x σ * s σ - t σ‖ ≤ ‖(p : ℚ_[p])‖ ^ n) (τ : Probe p) :
    ‖t τ‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
  obtain ⟨u,hu,rfl⟩ := hs
  obtain ⟨v,hv,rfl⟩ := ht
  rw [restriction_apply, test]
  refine congrFun (Detection.negativePD H (hu n) (hv n)
    (by exact_mod_cast NeZero.pos l) ?_).2 ⟨τ.point,right.probe_mem τ⟩
  intro σ
  refine ⟨(xs.restrict σ.point.ring (left.probe_mem σ)).teich l n,
    by erw [RootSeq.θmod_teich, RootsOf.restrict_zero], ?_⟩
  specialize h σ
  rw [restriction_apply, restriction_apply, disc_x, σ.valueBT_roots,
    ← map_mul, ← map_sub, RootsOf.teich,
    ← map_mul, ← map_sub, test, map_sub, map_mul, RootSeq.proj_teich,
    sub_eq_zero] at h
  exact h

private theorem jump_whole (H : Elementary)
    (hs : s ∈ left.whole p l) (ht : t ∈ right.whole p l)
    {B : ℝ} (h : ∀ σ, ‖(disc l xs).x σ * s σ - t σ‖ ≤ B) (τ : Probe p) :
    ‖t τ‖ ≤ B := by
  by_contra! hbad
  have hpos := ((norm_nonneg _).trans (h τ)).trans_lt hbad
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hpos (Padic.norm_p_lt_one (p := p))
  refine hn.not_ge ?_
  clear hn
  induction n with
  | zero =>
    obtain ⟨_,_,rfl⟩ := ht
    rw [restriction_apply, BT.map_inc, pow_zero]
    exact BT.norm_inc_le _
  | succ n ih =>
    exact jump_digit xs H hs ht (n+1) (fun σ ↦ (BT.norm_extra_digit _ n).mp
      ((h σ).trans_lt (hbad.trans_le ih))) τ

omit [NeZero l] in
private theorem norm_scale (a : BTGauss p l) (m : ℕ) :
    ‖(p : BTGauss p l)^m * a‖ = ‖(p : ℚ_[p])‖^m * ‖a‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (BTGauss p l)), ← map_pow, ← Algebra.smul_def,
    norm_smul, norm_pow]

theorem Jumps.assemblyStep : Elementary → Jumps := by
  intro H
  constructor
  intro p _ l _ xs s t hs ht B h τ
  change s ∈ left.functions p l at hs
  change t ∈ right.functions p l at ht
  obtain ⟨m,hm,hm'⟩ := ((clears hs).and (clears ht)).exists
  have hp : 0 < ‖(p : ℚ_[p])‖^m := pow_pos (norm_pos_iff.mpr (NeZero.ne _)) m
  refine le_of_mul_le_mul_left ?_ hp
  have e (σ) (f : Probe p → BTGauss p l) :
      ((p : Probe p → BTGauss p l)^m * f) σ = (p : BTGauss p l)^m * f σ := by simp
  rw [← norm_scale, ← e]
  exact jump_whole xs H hm hm' (fun σ ↦ by
    rw [e,e,mul_left_comm, ← mul_sub,norm_scale]
    exact mul_le_mul_of_nonneg_left (h σ) hp.le) τ

end PX
end OAI.NumberTheory.Transcendence.Deep
