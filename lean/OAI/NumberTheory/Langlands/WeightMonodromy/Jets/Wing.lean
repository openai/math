module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Ascent
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.ArithmeticGeometry.Langlands.PadicAlg

/-!
# A moving branch in Jensen experiments

A marker has a sheet and a uniformizer. We run a motion equation at
the drifted parameter. This file gives its scalar properties:

* a complementary scalar polynomial in the parameter (at each
  precision),
* degree one in Reed calculus,
* at active samples, deep coincidence with the shifted branch by
  drift matching.

On the outer samples the parameter can be reused from the center,
since the temperature vanishes anyway.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open ArithmeticGeometry.Langlands

open Sight Adic AinfOrder NumberField

variable {p : ℕ} [Fact p.Prime] {K : GField} {d : Drift p} {q : d.Trial}

local notation "T" => AinfOrder p K
local notation "A" => AinfC p
local notation "C♭" => Tilt p (Cp p)

/-- Drift matches also correct on residues of Cp.
As a hypothesis here to separate a small adic dependency. -/
def FrobeniusOK (q : d.Trial) : Prop :=
  ∀ (z : d.T.X) (i) (g), d.Match z i g q.contact →
    ∀ x : Cp p, ‖x‖ ≤ 1 → ‖g • x - x^(p^i)‖ < 1

/-- Data for moving a branch. -/
structure Wing (q : d.Trial) (σ : K →+* Cp p) where
  π : 𝓞 K
  e : ℕ
  u : Uniform σ π e
  tilt : unitBall C♭
  sharp : tilt.val.sharp = σ π

namespace Wing

variable {σ : K →+* Cp p} (w : Wing q σ)

instance [BoxBranchAPI] : Nonempty (Wing q σ) :=
  let ⟨π,e,u⟩ := BoxBranchAPI.uniform σ
  let ⟨v,h⟩ := Tilt.surjective_sharp (p := p) (σ π)
  have l : ‖v‖ ≤ 1 := by rw [← Tilt.norm_sharp,h]; exact (integerMap σ π).property
  ⟨π,e,u,⟨v,l⟩,h⟩

def spot : q.Ω → d.T.X :=
  Sum.elim (fun _ => q.c) (Sum.elim Subtype.val (fun _ => q.c))

def move (s : q.Ω) : unitBall C♭ :=
  ⟨d.y (spot s) w.tilt, d.int _ _ w.tilt.property⟩

def z (s : q.Ω) : A := WittVector.teichmuller p (w.move s)
def cast : A → T := motion p (sheet p σ 0) w.π
def x (s : q.Ω) := w.cast (w.z s)

private lemma dvd_teich {r : ℚ} (hr : 0 < r) (y : unitBall C♭)
    (l : ‖y.val‖ ≤ pRad p r) :
    boxBracket p r ∣ WittVector.teichmuller p y := by
  have h : ‖(boxTilt p r).val‖ = pRad p r := by rw [boxTilt_val p hr.le, Tilt.norm_scale]
  have k : ‖y.val / (boxTilt p r).val‖ ≤ 1 := by
    rwa [norm_div,h, div_le_one (pRad_pos ..)]
  rw [boxBracket_eq]
  apply map_dvd
  exact ⟨⟨_,k⟩, Subtype.ext (mul_div_cancel₀ _
    (norm_pos_iff.mp ((pRad_pos ..).trans_eq h.symm))).symm⟩

lemma slim : ∃ r : ℚ, 0 < r ∧ boxBracket p r ∣ WittVector.teichmuller p w.tilt ∧
    ∀ s, boxBracket p r ∣ w.z s := by
  have lp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let b := (1 / (w.e : ℝ))
  have hp := w.u.pos
  have hb : 0 < b := by unfold b; positivity
  have l : ‖w.tilt.val‖ = pRad p b := by rw [← Tilt.norm_sharp,w.sharp,w.u.norm]
  obtain ⟨r,rp,rl⟩ := exists_rat_btwn
    (show (0:ℝ) < b / (p:ℝ) ^ max q.dc q.dt by positivity)
  have rp' : 0 < r := by exact_mod_cast rp
  refine ⟨r,rp',dvd_teich rp' _ ?_, fun s => dvd_teich rp' _ ?_⟩
  · rw [l,pRad_le_pRad]
    exact rl.le.trans (div_le_self hb.le (one_le_pow₀ lp))
  obtain ⟨i,g,h,hg⟩ : ∃ i g, i ≤ max q.dc q.dt ∧ d.Match (spot s) i g q.contact := by
    rcases s with _ | (_|_)
    · exact ⟨_,_, le_max_left .., q.match_c⟩
    · exact ⟨_,_, le_max_right .., q.match_t _⟩
    · exact ⟨_,_, le_max_left .., q.match_c⟩
  have wle := hg.norm w.tilt
  rw [Drift.twist_apply,norm_pow,l] at wle
  apply le_of_pow_le_pow_left₀ (show p ^ i ≠ 0 by
    have := (Fact.out : p.Prime).pos; positivity) (pRad_nonneg ..)
  change ‖d.y _ _‖ ^ _ ≤ _
  rw [wle]
  convert (pRad_le_pRad (p := p)).mpr
    (show (r:ℝ) * (p:ℝ)^i ≤ b from (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ lp h) rp.le).trans ((lt_div_iff₀ (by positivity)).mp rl).le) using 1
  rw [pRad,pRad,← Real.rpow_mul_natCast (by positivity), Nat.cast_pow,neg_mul]

lemma grow {R : Type*} [CommRing R] {x y z : R} (h : x ∈ boxPair y z)
    {i j k : ℕ} (le : i+j ≤ k+1) : x ^ k ∈ boxPair (y ^ i) (z ^ j) := by
  rw [← List.prod_replicate, ← List.prod_replicate (a := z)]
  apply boxPair_pow_upper _ _ x k (by simpa)
  simp only [List.mem_replicate]
  rintro _ ⟨-,rfl⟩ _ ⟨-,rfl⟩
  exact h

variable [BoxBranchAPI]

private lemma dvd_p : w.cast 0 ∣ (p : T) := by
  have h := (BoxBranchAPI.sheet w.u 0).digit_dvd 1 p
  rw [pow_one, map_natCast] at h
  apply h.mpr
  simp only [map_natCast, Nat.cast_one]
  have : ‖(p : Cp p)‖ = pRad p 1 := by rw [PadicAlg.norm_p, pRad, Real.rpow_neg_one]
  rw [this,pRad_le_pRad]
  exact div_le_self zero_le_one (by exact_mod_cast w.u.pos)

open Polynomial in
/-- At any precision we have a polynomial complement. -/
lemma partner (i : ℕ) (b : ℚ) :
    ∃ (g : Polynomial T) (m : ℕ), ∀ s,
      boxScale p T b ∣ w.x s ^ i * (g.eval (algebraMap A T (w.z s))) - p ^ m := by
  let e := sheetIdem p (sheet p σ 0)
  let f := C (w.cast 0) - C e * X
  have mem : (p : Polynomial T) ∈ boxPair f X := by
    rw [← map_natCast C]
    obtain ⟨u,hu⟩ := w.dvd_p
    apply mem_boxPair.mpr
    refine ⟨C u,C u * C e, ?_⟩
    rw [hu,map_mul]
    unfold f
    ring
  obtain ⟨r,rp,-,l⟩ := w.slim
  obtain ⟨n,hn⟩ := exists_nat_gt (b/r)
  obtain ⟨g,k,hg⟩ := mem_boxPair.mp (grow mem (Nat.le_succ (i+n)))
  refine ⟨g,i+n,fun s => ?_⟩
  let t := algebraMap A T (w.z s)
  have ex : f.eval t = w.x s := by
    simp only [f,eval_sub,eval_C,eval_X,eval_mul,x,cast,motion,map_zero,e,t]
    ring
  have h := congrArg (Polynomial.eval t) hg
  simp only [eval_add, eval_mul,eval_pow,eval_X, eval_natCast, ex] at h
  have d : boxScale p T b ∣ t ^ n := by
    refine (boxScale_dvd p T ((div_lt_iff₀ rp).mp hn).le).trans ?_
    rw [boxScale_nat_mul p T n rp.le]
    exact pow_dvd_pow_of_dvd (map_dvd _ (l s)) _
  rw [← h,mul_comm (w.x s ^ i), sub_add_eq_sub_sub]
  change _ ∣ g.eval t * _ - _ - _
  rw [sub_self,zero_sub,dvd_neg]
  exact dvd_mul_of_dvd_right d _
lemma playable (s) : Playable (w.x s) := by
  intro b
  obtain ⟨g,k,h⟩ := w.partner 1 b
  refine ⟨k, ?_⟩
  obtain ⟨a,e⟩ := h s
  rw [pow_one] at e
  refine mem_boxPair.mpr ⟨g.eval (algebraMap A T (w.z s)),-a,?_⟩
  linear_combination e

open MT in
lemma degree {B : Bank} {O : Optic B p .base} [Echo.Console B] [O.OK] (R : Reed O) (s) :
    R.Degree (w.x s) 1 := by
  obtain ⟨r,rp,a,b⟩ := w.slim
  have e := (BoxBranchAPI.sheet w.u 0).assoc rp a (by
    rw [Ainf.thetaIterate_teichmuller,zpow_zero]
    exact w.sharp)
  refine (R.degree_branch σ 0).like (w.playable s) rp ?_
  rw [boxSlice,boxSlice]
  exact (le_antisymm (boxPair_mono e.dvd dvd_rfl) (boxPair_mono e.symm.dvd dvd_rfl)).trans
    (boxPair_congr (by
      rw [x,cast,motion,motion,add_sub_add_left_eq_sub,← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      rw [sub_sub_sub_cancel_left]
      exact dvd_sub (map_dvd _ (b s)) (map_dvd _ a)))

omit [BoxBranchAPI] in
open Polynomial in
private lemma algebraic (x : K) :
    IsIntegral ℚ_[p] (σ x) ∧ (minpoly ℚ_[p] (σ x)).natDegree ≤ Nat.card K.G := by
  let f := (minpoly ℚ x).map (algebraMap ℚ ℚ_[p])
  have m : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have h : aeval (σ x) f = 0 := by
    unfold f
    rw [aeval_map_algebraMap]
    simpa using (aeval_algHom_apply (σ.toRatAlgHom) x (minpoly ℚ x))
  refine ⟨⟨_,m,h⟩,(natDegree_le_of_dvd (minpoly.dvd _ _ h) m.ne_zero).trans ?_⟩
  unfold f
  rw [natDegree_map,K.card_G]
  exact minpoly.natDegree_le x

lemma contact (f : FrobeniusOK q) (h : Clear q K.G)
    (s : q.Ω) (i : ℕ) (g : Gp p) (ma : d.Match (spot s) i g q.contact)
    (τ : K →+* Cp p) (e : ∀ x, τ x = g • σ x)
    (r : ℚ) (l : (p:ℝ)^i * r ≤ q.contact / 2) :
    w.x s ∈ boxSlice p (branch p τ i) r := by
  rw [(BoxBranchAPI.branch τ i).mem_slice,zpow_natCast]
  have t := (BoxBranchAPI.branch σ 0).sheet_iff τ i (by omega) |>.mpr (fun x => by
    rw [e,sub_zero,Int.toNat_natCast]
    exact f _ _ _ ma _ (integerMap σ x).property)
  rw [x,cast,motion,map_add,map_sub,map_one,map_mul,map_sub,eval_left,eval_right,t,
      (BoxBranchAPI.branch τ i).eval_idem_same,one_mul,sub_self,zero_add,z,
      Ainf.thetaIterate_teichmuller,zpow_natCast,Witt.pfrobEquiv_pow_apply,
      norm_sub_rev,e, ← w.sharp]
  obtain ⟨n,hn,c⟩ := h
  refine (ma.close.small _ w.tilt.property n ?_ ?_).mono ?_
  · rw [w.sharp]; exact (algebraic _).1
  · rw [w.sharp]; exact (algebraic _).2.trans hn
  linarith

end Wing
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
