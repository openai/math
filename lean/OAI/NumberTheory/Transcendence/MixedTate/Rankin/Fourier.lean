module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Unfold
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.LSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! # Horizontal integrals of the unfolded Eisenstein product -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular MeasureTheory Set Function.Periodic
open scoped Real

/-! ### Exponential damping -/

abbrev Pair := ℕ+ × ℕ+

def depth (p : Pair) : ℕ := p.1.val * p.2.val

lemma depth_pos (p : Pair) : 0 < depth p := mul_pos p.1.pos p.2.pos

def dec (y : ℝ) (n : ℕ) := Real.exp (-4*π*n*y)

lemma dec_pos (y : ℝ) (n : ℕ) : 0 < dec y n := Real.exp_pos _

lemma dec_mul (y : ℝ) (m n : ℕ) : dec y (m*n) = dec (y*m) n := by
  unfold dec
  rw [Nat.cast_mul]
  ring_nf

lemma dec_anti {y : ℝ} (hy : 0 < y) : Antitone (dec y) := by
  intro m n h
  rw [dec,dec,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left
    (by exact_mod_cast h) (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))) hy.le

lemma dec_split {y : ℝ} (hy : 0 < y) {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) :
    dec y k ≤ dec (y/2) m * dec (y/2) n :=
  calc
    _ = dec (y/2) k * dec (y/2) k := by unfold dec; rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul (dec_anti (half_pos hy) hm) (dec_anti (half_pos hy) hn)
      (dec_pos ..).le (dec_pos ..).le

lemma sum_pow_dec {y : ℝ} (hy : 0 < y) (k : ℕ) :
    Summable (fun d : ℕ+ => (d.val : ℝ)^k * dec y d.val) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul k (show 0 < 4*π*y by positivity)
  apply (h.subtype _).congr
  intro d
  rw [Function.comp_apply,dec]
  congr 2
  ring!

lemma sum_dec {y : ℝ} (hy : 0 < y) :
    Summable (fun d : ℕ+ => dec y d.val) := by simpa using sum_pow_dec hy 0

lemma sum_pair_dec {y : ℝ} (hy : 0 < y) (k : ℕ) :
    Summable (fun p : Pair => (p.2.val : ℝ)^k * dec y (depth p)) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (dec_pos ..).le)
    ?_ ((sum_dec (half_pos hy)).mul_of_nonneg (sum_pow_dec (half_pos hy) k)
      (fun _ => (dec_pos ..).le) (fun d => mul_nonneg (by positivity) (dec_pos ..).le))
  intro p
  rw [mul_left_comm (dec ..)]
  exact mul_le_mul_of_nonneg_left (dec_split hy (Nat.le_mul_of_pos_right _ p.2.pos)
    (Nat.le_mul_of_pos_left _ p.1.pos)) (by positivity)

def inflate (e : ℕ+) (p : Pair) : Pair := (e * p.1,e * p.2)

lemma sum_triple {y : ℝ} (hy : 0 < y) :
    Summable (fun p : ℕ+ × Pair => dec y (depth (inflate p.1 p.2))) := by
  have h : Summable (fun p : Pair => dec (y/2) (depth p)) := by
    simpa using sum_pair_dec (half_pos hy) 0
  refine Summable.of_nonneg_of_le (fun _ => (dec_pos ..).le) ?_
    ((sum_dec (half_pos hy)).mul_of_nonneg h (fun _ => (dec_pos ..).le)
      (fun _ => (dec_pos ..).le))
  rintro ⟨e,c,d⟩
  apply dec_split hy
  · exact (Nat.le_mul_of_pos_right _ c.pos).trans (Nat.le_mul_of_pos_right _ (e*d).pos)
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ e.pos) (Nat.le_mul_of_pos_left _ e.pos)

/-! ### Twists -/

open ZMod (stdAddChar)

variable (m : ℕ) {M : ℕ} [NeZero M]

def twist (r s : ZMod M) (d : ℕ) :=
  stdAddChar (r*d : ZMod M) - stdAddChar (s*d : ZMod M) +
    (-1:ℂ)^m * (stdAddChar (-(r*d : ZMod M)) - stdAddChar (-(s*d : ZMod M)))

lemma twist_bound (r s : ZMod M) (d : ℕ) : ‖twist m r s d‖ ≤ 4 := by
  have h (a b : ZMod M) : ‖stdAddChar a - stdAddChar b‖ ≤ 2 :=
    (norm_sub_le ..).trans (by rw [AddChar.norm_apply,AddChar.norm_apply]; norm_num)
  unfold twist
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (add_le_add (h ..) (h ..)).trans (by norm_num)

lemma twist_scale (a : ZMod M) (e d : ℕ) :
    twist m a 1 (e*d) = twist m (a*e : ZMod M) e d := by
  simp only [twist, Nat.cast_mul, one_mul, mul_assoc]

def lip (m : ℕ) := (-2 * π * Complex.I)^(m+2) / (m+1).factorial

def mode (r s : ZMod M) (d : ℕ) : ℂ := lip m * (d:ℂ)^(m+1) * twist m r s d

lemma conj_lip : conj (lip m) = (-1:ℂ)^m * lip m := by
  have he : conj (-2*π*Complex.I) = (-1:ℂ) * (-2*π*Complex.I) := by simp [map_ofNat]
  rw [lip,map_div₀,map_natCast,map_pow,he,mul_pow]
  ring

lemma conj_twist (r s : ZMod M) (d : ℕ) :
    conj (twist m r s d) = (-1:ℂ)^m * twist m r s d := by
  rw [twist,map_add,map_mul (starRingEnd ℂ),map_pow,map_neg,map_one,map_sub,map_sub]
  simp only [← AddChar.map_neg_eq_conj,neg_neg]
  rw [mul_add,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,add_comm]

lemma conj_mode (r s : ZMod M) (d : ℕ) :
    conj (mode m r s d) = mode m r s d := by
  rw [mode,map_mul,map_mul,map_pow,map_natCast,conj_lip,conj_twist]
  have h : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [← mul_pow]; simp
  linear_combination lip m * (d:ℂ)^(m+1) * twist m r s d * h

lemma mode_bound (r s : ZMod M) (d : ℕ) :
    ‖mode m r s d‖ ≤ (‖lip m‖ * 4) * d^(m+1) := by
  rw [mode,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_right_comm _ _ (d^(m+1):ℝ)]
  exact mul_le_mul_of_nonneg_left (twist_bound ..) (by positivity)

/-! ### Fourier expansion -/

def lips (m : ℕ) (w : ℂ) : ℂ := ∑' n : ℤ, 1 / (w+n)^(m+2)

lemma lips_sum (w : ℂ) : Summable (fun n : ℤ => 1 / (w+n)^(m+2)) := by
  simpa only [Int.cast_one,one_mul,zpow_natCast,one_div] using
    EisensteinSeries.linear_right_summable w 1 (k := ((m+2:ℕ):ℤ)) (by omega)

lemma lips_neg (w : ℂ) : lips m (-w) = (-1:ℂ)^m * lips m w := by
  unfold lips
  rw [← tsum_comp_neg, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h : ((-1:ℂ) ^ (m+2))⁻¹ = (-1:ℂ)^m := by rw [← inv_pow]; simp; ring
  rw [Int.cast_neg, show -w + -(n:ℂ) = (-1:ℂ)*(w+n) by ring,
    mul_pow, one_div,mul_inv,h,one_div]

lemma lips_expansion (z : ℍ) (c : ℕ+) (t : ℤ) :
    HasSum (fun d : ℕ+ => lip m * (d.val:ℂ)^(m+1) *
      stdAddChar (t * d.val : ZMod M) * qParam 1 z ^ (c.val*d.val))
      (lips m (c.val * (z:ℂ) + t/M)) := by
  let w : ℍ := ⟨c.val * (z:ℂ) + t/M,by simp [Complex.div_im]; positivity⟩
  change HasSum _ (lips m w)
  have he : lips m w = lip m * ∑' d : ℕ+, (d.val:ℂ)^(m+1) *
      Complex.exp (2*π*Complex.I*w)^d.val :=
    EisensteinSeries.qExpansion_identity_pnat (k := m+1) (by omega) w
  have hs : Summable (fun d : ℕ+ => (d.val:ℂ)^(m+1) *
      Complex.exp (2*π*Complex.I*w)^d.val) := by
    simpa only [PNat.one_coe,Nat.cast_one,mul_one,Function.comp_def] using!
      (summable_pow_mul_cexp (m+1) 1 w).subtype (0 < ·)
  rw [he]
  apply (hs.hasSum.mul_left (lip m)).congr_fun
  intro d
  have h := ZMod.stdAddChar_coe (N := M) (t * (d.val:ℤ))
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast] at h
  rw [h, qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  dsimp [w]
  rw [Nat.cast_mul]
  ring

def band (m : ℕ) (r s : ZMod M) (w : ℂ) :=
  lips m (w + r.val/M) - lips m (w + s.val/M)

lemma band_pair (r s : ZMod M) (z : ℍ) (c : ℕ+) :
    HasSum (fun d : ℕ+ => mode m r s d.val * qParam 1 z ^ (c.val*d.val))
      (band m r s (c.val * (z:ℂ)) + band m r s (-(c.val * (z:ℂ)))) := by
  have h := lips_expansion (M := M) m z c
  have hp := (h (r.val:ℤ)).sub (h (s.val:ℤ))
  have hn := ((h (-(r.val:ℤ))).sub (h (-(s.val:ℤ)))).mul_left ((-1:ℂ)^m)
  simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,neg_mul,neg_div] at hp hn
  rw [mul_sub, ← lips_neg, ← lips_neg] at hn
  have hn' (x y : ℂ) : -(x + -y) = -x+y := by ring
  rw [hn', hn'] at hn
  apply (hp.add hn).congr_fun
  intro d
  unfold mode twist
  ring

variable {r s : ZMod M}

lemma band_sum (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    HasSum (fun c : ℤ => band m r s (c*z)) (eis m r s z) := by
  have h := (properties m hr hs).summable z.im_pos
  apply h.hasSum.prod_fiberwise
  intro c
  apply ((lips_sum m _).hasSum.sub (lips_sum m _).hasSum).congr_fun
  intro n
  simp [lat, add_right_comm]

lemma q_norm (z : ℍ) (n : ℕ) :
    ‖qParam 1 z ^ n‖ = dec (z.im/2) n := by
  rw [norm_pow, qParam, Complex.ofReal_one,div_one, Complex.norm_exp,
    ← Real.exp_nat_mul]
  simp [dec]
  ring

lemma flatten {α β : Type*} {f : α × β → ℂ} {g : α → ℂ} {a : ℂ}
    (ha : HasSum g a) (h : ∀ i, HasSum (fun j => f (i,j)) (g i))
    (hs : Summable f) : HasSum f a :=
  (hs.hasSum.prod_fiberwise h).unique ha ▸ hs.hasSum

lemma sum_int_pair {f : ℤ → ℂ} {x : ℂ} (h : HasSum f x) :
    HasSum (fun c : ℕ+ => f c.val + f (- (c.val:ℤ))) (x - f 0) := by
  rw [← h.tsum_eq,tsum_int_eq_zero_add_tsum_pnat h.summable, add_assoc,
    add_sub_cancel_left]
  have hi : Function.Injective (fun c : ℕ+ => (c.val:ℤ)) :=
    Int.ofNat_injective.comp Subtype.val_injective
  exact (h.summable.comp_injective hi).hasSum.add
    (h.summable.comp_injective (neg_injective.comp hi)).hasSum

lemma eis_modes (hr : r ≠ 0) (hs : s ≠ 0) (z : ℍ) :
    HasSum (fun p : Pair => mode m r s p.2.val * qParam 1 z ^ depth p)
      (eis m r s z - band m r s 0) := by
  have h := sum_int_pair (band_sum m hr hs z)
  simp only [Int.cast_neg,Int.cast_natCast,neg_mul,Int.cast_zero,zero_mul] at h
  refine flatten h (band_pair m r s z) ?_
  apply ((sum_pair_dec (half_pos z.im_pos) (m+1)).mul_left (‖lip m‖ * 4)).of_norm_bounded
  intro p
  rw [norm_mul,q_norm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mode_bound ..) (dec_pos ..).le

/-! ### Horizontals -/

variable (f : Newform)

lemma horizontal_eis (hr : r ≠ 0) (hs : s ≠ 0) {y : ℝ} (hy : 0 < y) :
    HasSum (fun p : Pair => mode m r s p.2.val * f.a (depth p) * dec y (depth p))
      (∫ x in Ioc (0:ℝ) 1, conj (eis m r s (hz hy x)) * f (hz hy x)) := by
  have h := horizontal hy f _ _ depth (fun x => eis_modes m hr hs (hz hy x))
  simp only [conj_mode,map_sub,sub_mul] at h
  have h0 : (∫ x in Ioc (0:ℝ) 1, f (hz hy x)) = 0 := by
    simpa [f.a_zero] using (hcoeff hy f 0).symm
  rw [integral_sub,integral_const_mul,h0,mul_zero,sub_zero] at h
  · exact h
  · exact ((((continuous_eis m hr hs).star.mul (hcusp f)).comp (hz_cont hy))).integrableOn_Ioc
  · exact (continuous_const.mul ((hcusp f).comp (hz_cont hy))).integrableOn_Ioc

/-! ### Vertical integration -/

def gammaWeight (m : ℕ) (t : ℝ) (n : ℕ) (y : ℝ) :=
  max (y - t) 0 ^ (m+1) * dec y n

lemma gamma_nonneg (t : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ gammaWeight m t n y :=
  mul_nonneg (pow_nonneg (le_max_right ..) _) (dec_pos ..).le

def mass (m : ℕ) (t : ℝ) (n : ℕ) :=
  (m+1).factorial / (4*π*n)^(m+2) * dec t n

lemma mass_pos (t : ℝ) {n : ℕ} (hn : 0 < n) : 0 < mass m t n :=
  mul_pos (by positivity) (dec_pos ..)

lemma gamma_mass {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    (∫ y in Ioi (0:ℝ), gammaWeight m t n y) = mass m t n := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi ht)]
  swap
  · rintro y ⟨-,hy⟩
    rw [gammaWeight,max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]
    simp
  rw [← (measurePreserving_add_right volume t).setIntegral_preimage_emb
    (measurableEmbedding_addRight _),show (·+t) ⁻¹' Ioi t = Ioi 0 by ext; simp]
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < ((m+1:ℕ):ℝ)+1 by positivity) (show 0 < 4*π*n by positivity)
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at he
  simp only [Real.rpow_natCast] at he
  rw [one_div,inv_pow,mul_comm _ ((m+1).factorial : ℝ), ← div_eq_mul_inv] at he
  rw [mass, ← he, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  beta_reduce
  rw [gammaWeight,add_sub_cancel_right,max_eq_left hx.le,dec,dec,mul_add, Real.exp_add]
  simp only [neg_mul,mul_assoc]

lemma gamma_int {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (gammaWeight m t n) (Ioi (0:ℝ)) := by
  by_contra h
  exact (mass_pos m t hn).ne' ((gamma_mass m ht hn).symm.trans (integral_undef h))

lemma integrate_gamma {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℂ) (C : Pair → ℂ)
    (hg : ∀ y, 0 < y → HasSum (fun p => C p * gammaWeight m t (depth p) y) (g y))
    (hs : Summable (fun p => C p * mass m t (depth p))) :
    HasSum (fun p => C p * mass m t (depth p)) (∫ y in Ioi (0:ℝ), g y) := by
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun y hy => (hg y hy).tsum_eq)]
  have he p : C p * mass m t (depth p) =
      ∫ y in Ioi (0:ℝ), C p * gammaWeight m t (depth p) y := by
    rw [integral_const_mul,integral_complex_ofReal,gamma_mass m ht (depth_pos p)]
  simp_rw [he]
  apply hasSum_integral_of_summable_integral_norm (fun p =>
    (gamma_int m ht (depth_pos p)).ofReal.const_mul _)
  apply hs.norm.congr
  intro p
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gamma_nonneg ..),
    Real.norm_of_nonneg (mass_pos m t (depth_pos p)).le,integral_const_mul,
    gamma_mass m ht (depth_pos p)]

lemma strip_gamma {t : ℝ} (ht : 0 ≤ t) (g : ℍ → ℂ) (C : Pair → ℂ)
    (hi : IntegrableOn (fun z => z.im^2 • g z) strip)
    (hg : ∀ y (hy : 0 < y), HasSum (fun p => C p * gammaWeight m t (depth p) y)
      (∫ x in Ioc (0:ℝ) 1, g (hz hy x)))
    (hs : Summable (fun p => C p * mass m t (depth p))) :
    HasSum (fun p => C p * mass m t (depth p)) (∫ z in strip, z.im^2 • g z) := by
  let G (p : ℝ × ℝ) := g (ofComplex ⟨p.1,p.2⟩)
  have he : g = fun z => G (xy z) := by
    funext z
    change g z = g (ofComplex z)
    simp
  rw [he] at hi ⊢
  rw [xy_integrableOn_iff strip_measurableSet,strip_xy,IntegrableOn,
    Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [xy_setIntegral strip_measurableSet,strip_xy, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm G hi]
  apply integrate_gamma m ht _ _ _ hs
  intro y hy
  specialize hg y hy
  rw [he] at hg
  exact hg

def amplitude (e : ℕ) (K : ℂ) (r s : ZMod M) (p : Pair) :=
  2 * Complex.I * K * header m M e * mode m r s p.2.val * f.a (depth p)

lemma model_gamma {δ : ℝ} (hδ : 0 < δ) (e : ℕ) (K : ℂ)
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hi : IntegrableOn (model m f δ e K r s) strip)
    (hsum : Summable (fun p =>
      amplitude m f e K r s p * mass m (δ * e^2) (depth p))) :
    HasSum (fun p => amplitude m f e K r s p * mass m (δ * e^2) (depth p))
      (2 * Complex.I * ∫ z in strip, model m f δ e K r s z) := by
  let A y := 2 * Complex.I * K * header m M e * ramp m (δ * e^2) y
  let g (z : ℍ) := A z.im * (conj (eis m r s z) * f z)
  have he : (fun z => 2 * Complex.I * model m f δ e K r s z) =
      (fun z => z.im^2 • g z) := by
    funext z
    simp only [g,A,model,companion,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [← integral_const_mul,he]
  refine strip_gamma m (by positivity) g _ (he ▸ hi.const_mul _) ?_ hsum
  intro y hy
  change HasSum _ (∫ x in Ioc (0:ℝ) 1, A y * (conj (eis m r s (hz hy x)) * f (hz hy x)))
  rw [integral_const_mul]
  apply ((horizontal_eis m f hr hs hy).mul_left _).congr_fun
  intro p
  unfold amplitude gammaWeight A ramp
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-! ### Combining scalars -/

lemma constants (M e : ℕ) :
    2 * Complex.I * header m M e * lip m =
      (M:ℂ)^(m+2) / (m+1) * (4*π:ℂ)^(m+2) / ((e:ℂ)^(m+2) * (m+1).factorial) := by
  have he : (4*π:ℂ) = (2 * Complex.I) * (-2 * π * Complex.I) := by
    linear_combination (4*π:ℂ) * Complex.I_sq
  rw [header,lip,div_pow,he,mul_pow (2*Complex.I),pow_succ (2*Complex.I) (m+1),
    div_mul_eq_div_div]
  ring

def pref (u : ZMod M) := (f.eps u.val)⁻¹ * (M:ℂ)^(m+2) / ((m:ℂ)+1)

def testWeight (δ : ℝ) (a : ZMod M) (p : Pair) :=
  twist m a 1 p.2.val * dec δ (depth p) /
    ((p.1.val : ℂ)^(m+2) * p.2.val)

def atom (δ : ℝ) (a : ZMod M) (p : ℕ+ × Pair) :=
  (p.1.val : ℂ) * f.eps p.1.val * f.a (depth p.2) *
    testWeight m δ a (inflate p.1 p.2)

lemma depth_inflate (e : ℕ+) (p : Pair) :
    depth (inflate e p) = (e.val)^2 * depth p := by
  simp only [depth, inflate, PNat.mul_coe]
  ring

lemma amplitude_alt (e : ℕ) (K : ℂ) (r s : ZMod M) (p : Pair) :
    amplitude m f e K r s p =
      (2 * Complex.I * header m M e * lip m) *
        (K * (p.2.val:ℂ)^(m+1) * twist m r s p.2.val * f.a (depth p)) := by
  unfold amplitude mode
  ring

lemma amplitude_arith (a b P e F U E d T A c D : ℂ)
    (hb : b ≠ 0) (hP : P ≠ 0) (he : e ≠ 0) (hF : F ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    a / b * P^(m+2) / (e^(m+2) * F) *
        (U * E * d^(m+1) * T * A) *
        (F / (P*(c*d))^(m+2) * D) =
      U * a / b *
        (e * E * A * (T * D / ((e*c)^(m+2) * (e*d)))) := by
  field_simp
  ring

lemma amplitude_mass (δ : ℝ) (u a : ZMod M) (e : ℕ+) (p : Pair) :
    amplitude m f e.val (shiftCoeff f u e.val) (a * e.val : ZMod M) e.val p *
      mass m (δ * (e.val:ℝ)^2) (depth p) =
      pref m f u * atom m f δ a (e,p) := by
  rw [amplitude_alt,constants]
  simp only [mass,pref,shiftCoeff,atom,testWeight,depth_inflate,dec_mul,Nat.cast_pow]
  simp only [inflate, PNat.mul_coe,twist_scale, Nat.cast_mul]
  have hd : (depth p : ℂ) = p.1.val * (p.2.val:ℂ) := Nat.cast_mul ..
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,hd]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply amplitude_arith
  · exact_mod_cast (Nat.succ_ne_zero m)
  · exact mul_ne_zero (by norm_num) hπ
  · exact_mod_cast e.pos.ne'
  · exact_mod_cast Nat.factorial_ne_zero _
  · exact_mod_cast p.1.pos.ne'
  · exact_mod_cast p.2.pos.ne'

lemma testWeight_bound (δ : ℝ) (a : ZMod M) (p : Pair) :
    (depth p:ℝ) * ‖testWeight m δ a p‖ ≤ 4 * dec δ (depth p) := by
  simp only [testWeight,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (dec_pos ..).le]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (4 * _)]
  refine mul_le_mul ?_
    (mul_le_mul_of_nonneg_right (twist_bound ..) (dec_pos ..).le)
    (mul_nonneg (norm_nonneg _) (dec_pos ..).le) (by positivity)
  rw [depth,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast p.1.pos) (by omega))
    (by positivity)

lemma a_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖f.a n‖ ≤ C*n := by
  obtain ⟨C,hC,h⟩ := second_moment f
  refine ⟨C,hC,fun n hn => (sq_le_sq₀ (by positivity) (by positivity)).mp ?_⟩
  apply le_trans _ (h n hn)
  exact Finset.single_le_sum (f := fun k => ‖f.a k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)

lemma atom_sum {δ : ℝ} (hδ : 0 < δ) (a : ZMod M) :
    Summable (atom m f δ a) := by
  obtain ⟨C,hC,h⟩ := a_bound f
  apply (((sum_triple hδ).mul_left 4).mul_left C).of_norm_bounded
  rintro ⟨e,p⟩
  simp only [atom,norm_mul,Complex.norm_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left (testWeight_bound m δ a (inflate e p)) hC)
  rw [← mul_assoc C]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [depth_inflate,Nat.cast_mul,Nat.cast_pow,mul_left_comm C]
  refine mul_le_mul ?_ (h _ (depth_pos p)) (norm_nonneg _) (sq_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((f.eps.norm_le_one _).trans
    (by exact_mod_cast e.pos)) (by positivity)

variable [Nontrivial (ZMod M)] {f} (F : SiegelDomain (Gamma1 M))
  {q : ℕ} {u a : ZMod M} (h : Good f q u a) {δ : ℝ}

include h

theorem atom_fiber (hδ : 0 < δ) (e : ℕ+) :
    HasSum (fun p : Pair => pref m f u * atom m f δ a (e,p))
      (contribution m f F δ q u a e.val) := by
  by_cases he : IsUnit (e.val : ZMod M)
  · obtain ⟨hi,hc⟩ := h.contrib m F hδ he
    rw [hc]
    simp_rw [← amplitude_mass]
    apply model_gamma m f hδ _ _ (h.unit_a.mul he).ne_zero he.ne_zero hi
    simp_rw [amplitude_mass]
    exact ((atom_sum m f hδ a).prod_factor e).mul_left _
  · rw [h.contrib_bad m F he]
    apply hasSum_zero.congr_fun
    intro p
    unfold atom testWeight
    rcases h.bad he with hε|ha
    · simp [hε]
    · have : twist m a 1 (inflate e p).2.val = 0 := by
        simp only [inflate,PNat.mul_coe,twist_scale,ha]
        simp [twist]
      simp [this]

omit h in
lemma sum_pos {c : ℕ → ℂ} {v : ℂ} (hv : HasSum c v) (hc : c 0 = 0) :
    HasSum (fun n : ℕ+ => c n.val) v := by
  have hi : Function.Injective (fun n : ℕ+ => n.val) := Subtype.val_injective
  refine (hi.hasSum_iff ?_).mpr hv
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · exact hc
  · exact (hn ⟨⟨n,hp⟩,rfl⟩).elim

theorem contribution_eq (hδ : 0 < δ) :
    (∑' e, contribution m f F δ q u a e) = pref m f u * ∑' p, atom m f δ a p := by
  have hs := (h.sum_contribution m F hδ).summable.hasSum
  have hz : ¬ IsUnit ((0:ℕ):ZMod M) := by simp
  have hs' := sum_pos hs (h.contrib_bad m F hz)
  exact hs'.unique ((((atom_sum m f hδ a).hasSum).mul_left _).prod_fiberwise
    (atom_fiber m F h hδ))

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
