module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Path
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Rotor: perturbed literal tips; also a local contact via θ
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed
open scoped _root_.NumberField

variable {p : Nat.Primes} {K : GField}

def period (n : ℕ) : ℤ := -((n+1 : ℕ) : ℤ)

lemma period_anti : StrictAnti period := fun a b h => by unfold period; omega

/-- A fan whose tips are literal period shifts. -/
structure Rotor (d : ℝ) (C : Crown p K.G) (i : K.G) (ι : K →+* Cp p)
    (π : 𝓞 K) (e : ℕ) (f : Fan p) (j : ℕ → K.G) : Prop extends f.OK d (C.root i) where
  same (n) : AinfOrder.sheet p (σ ι i) 0 = AinfOrder.sheet p (σ ι (j n)) (-period n)
  tip (n) : IsRoot (f.tip n)
  image (n) : (Ainf.thetaIterate p (Cp p) (-period n) (f.tip n) : Cp p) = σ ι (j n) π
  time (n) : d * f.t n = (logPrime p / e) * (p.val : ℝ) ^ period n

variable {C : Crown p K.G} {i : K.G} {ι : K →+* Cp p} {π : 𝓞 K} {e : ℕ}

private lemma sigma_surj (ι : K →+* Cp p) : Function.Surjective (σ ι) := by
  intro τ
  let := ι.toAlgebra
  let E := Normal.algHomEquivAut ℚ (Cp p) K
  refine ⟨(E τ.toRatAlgHom)⁻¹,?_⟩
  rw [σ, inv_inv]
  exact RingHom.ext fun x => DFunLike.congr_fun (E.symm_apply_apply τ.toRatAlgHom) x

private lemma iter_teich {z : Ground p} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    (Ainf.thetaIterate p (Cp p) n (cpTeich z) : Cp p) = z.sharp ^ p.val ^ n := by
  rw [cpTeich_eq hz, Ainf.thetaIterate_teichmuller, zpow_natCast,
    Witt.pfrobEquiv_pow_apply, Tilt.coe_sharpInt, ← map_pow]
  rfl

private lemma rad_exp (p : Nat.Primes) (a : ℝ) :
    pRad p a = Real.exp (-(a * logPrime p)) := by
  rw [pRad, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos), mul_neg, mul_comm]
  rfl

private lemma norm_sub {a b : Cp p} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  have h : dist 0 b < dist a 0 := by simpa
  rw [← dist_eq_norm_sub, IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ h.ne',
    max_eq_left h.le, dist_zero_right]

private lemma kick {z : Ground p} {α : Cp p} {v : ℝ} (hv : 0 < v)
    (hz : ‖z‖ = Real.exp (-v)) (ha : ‖α‖ = Real.exp (-v)) (n : ℕ) :
    ∃ c : Ground p, ‖c‖ = Real.exp (-(v * (p.val : ℝ)^ period n)) ∧
      (Ainf.thetaIterate p (Cp p) (-period n) (cpTeich z + cpTeich c) : Cp p) = α := by
  let r := p.val ^ (n+1)
  have hr : 1 < r := one_lt_pow₀ p.2.one_lt (by omega)
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (α - z.sharp ^ r) (show 0 < r by omega)
  obtain ⟨c,rfl⟩ := exists_sharp p x
  have hs : ‖z.sharp ^ r‖ < ‖α‖ := by
    rw [norm_pow,Tilt.norm_sharp,hz,ha,← Real.exp_nat_mul,Real.exp_lt_exp]
    nlinarith
  have he : (p.val : ℝ)^ period n = (r:ℝ)⁻¹ := by
    rw [period,zpow_neg,zpow_natCast,←Nat.cast_pow]
  have h : ‖c‖ = Real.exp (-(v * (r:ℝ)⁻¹)) := by
    apply (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le (show r ≠ 0 by omega)).mp
    rw [←Tilt.norm_sharp,←norm_pow,hx,norm_sub hs,ha,←Real.exp_nat_mul]
    congr 1
    field_simp
  rw [he]
  refine ⟨c,h,?_⟩
  have hz1 : ‖z‖ ≤ 1 := by rw [hz,Real.exp_le_one_iff,neg_nonpos]; exact hv.le
  have hc1 : ‖c‖ ≤ 1 := by rw [h,Real.exp_le_one_iff,neg_nonpos]; positivity
  rw [period,neg_neg,map_add,Subring.coe_add,iter_teich hz1,iter_teich hc1]
  exact (eq_sub_iff_add_eq'.mp hx)

lemma Sheet.rotor [BoxBranchAPI] (s : Sheet C i ι π e) (u : ℝ) :
    ∃ d f j, u < d ∧ Rotor d C i ι π e f j := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  let v := logPrime p / e
  have hv : 0 < v := div_pos (logPrime_pos p) (by exact_mod_cast s.uniform.pos)
  have ha {k} (h : AinfOrder.Uniform (σ ι k) π e) :
      ‖σ ι k π‖ = Real.exp (-v) := by
    rw [h.norm,rad_exp]; congr 2; unfold v; ring
  obtain ⟨z,hz⟩ := exists_sharp p (C.root i)
  have hn : ‖z‖ = Real.exp (-v) := by
    rw [←Tilt.norm_sharp,hz,s.root _ s.mem,ha s.uniform]
  have hz1 : ‖z‖ < 1 := by rw [hn,Real.exp_lt_one_iff,neg_lt_zero]; exact hv

  have same (n : ℕ) : ∃ k, AinfOrder.sheet p (σ ι i) 0 =
      AinfOrder.sheet p (σ ι k) (-period n) := by
    obtain ⟨τ,h⟩ := (BoxBranchAPI.branch (σ ι i) 0).sheet_represent (-period n)
    obtain ⟨k,rfl⟩ := sigma_surj ι τ
    exact ⟨_,h.symm⟩
  choose j hj using same
  choose c hc hi using fun n =>
    kick hv hn (ha ((BoxBranchAPI.sheet s.uniform 0).uniform (hj n))) n

  obtain ⟨a,h⟩ := exists_rat_gt (max 1 (u/v))
  obtain ⟨ha,hu⟩ := max_lt_iff.mp h
  let f : Fan p := ⟨cpTeich z,c,fun n => (p.val : ℝ) ^ period n / a⟩
  have ht n : a * v * f.t n = v * (p.val : ℝ) ^ period n := by
    simp only [f]; field_simp
  refine ⟨a*v,f,j,(div_lt_iff₀ hv).mp hu,{
    pos := by positivity
    root := teich_root hz1
    center := (theta_teich hz1.le).trans hz
    norm n := by rw [ht]; exact hc n
    anti := fun _ _ h' => div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ hp.le (period_anti.antitone h')) (by positivity)
    bounds n := by
      simp only [f]
      refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
      exact (zpow_lt_one_of_neg₀ hp (by unfold period; omega)).trans ha
    rat n := ⟨(p.val : ℚ)^period n / a,by push_cast; rfl⟩
    same := hj
    tip n := by
      refine root_add (teich_root hz1) (teich_root (z := c n) ?_)
      rw [hc,Real.exp_lt_one_iff,neg_lt_zero]
      positivity
    image := hi
    time := ht
  }⟩

variable [BoxBranchAPI] {r : Request K}

lemma Rotor.hit {f : Fan p} {d j} (s : Sheet C r.g ι r.π e)
    (h : Rotor d C r.g ι r.π e f j) (n : ℕ) (q) :
    r.Hits ι (period n) (j n) (f.tip n) q := by
  have hh : r.Return ι (period n) (j n) := h.same _
  exact slice_assoc (hh.assoc ⟨e,s.uniform⟩ (h.tip _) (h.image _))

lemma Sheet.touch (s : Sheet C r.g ι r.π e) {j t y} (hj : j ∈ C.tips)
    (hy : IsRoot y) (ht : 0 < t) (hd : dist (theta p y) (C.root j) ≤ Real.exp (-t)) :
    ∃ y', IsRoot y' ∧ (∀ q, r.Hits ι 0 j y' q) ∧
      ∀ q : ℚ, 0 ≤ q → q * logPrime p ≤ t → r.Close ι y y' q := by
  obtain ⟨z,hz⟩ := exists_sharp p (C.root j - theta p y)
  have hn : ‖z‖ ≤ Real.exp (-t) := by
    rwa [←Tilt.norm_sharp,hz,←dist_eq_norm_sub,dist_comm]
  have hz1 := hn.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hr := root_add hy (teich_root hz1)
  refine ⟨_,hr,fun q => ?_,fun q hq he => ?_⟩
  · have hh : r.Return ι 0 j := by rw [Request.Return,neg_zero]; exact s.same _ hj
    refine slice_assoc (hh.assoc ⟨_,s.uniform⟩ hr ?_)
    rw [neg_zero,Ainf.thetaIterate_zero]
    change theta p (y + cpTeich z) = _
    rw [map_add,theta_teich hz1.le,hz,add_sub_cancel,s.root _ hj]
  · apply Request.close_of_thick_sub
    rw [add_sub_cancel_left]
    apply thick_cpTeich hq
    rw [rad_exp]
    exact hn.trans (Real.exp_le_exp.mpr (neg_le_neg he))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
