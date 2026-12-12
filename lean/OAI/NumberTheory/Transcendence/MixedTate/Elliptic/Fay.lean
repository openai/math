module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta

/-!
# Theta and addition on the elliptic curve

Two Fay identities for the Kronecker function. These will also be useful
for cyclic identities involving many factors. We use a log derivative of
the second identity to derive the chord law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane

variable {x y z : ℂ} {τ : ℍ} {w : ℂ}

lemma hasDeriv_L (hx : x ∉ lat τ) :
    HasDerivAt (L τ) (- ℘[stdPair τ] x - eta τ) x := by
  rw [show - ℘[stdPair τ] x - eta τ = deriv (L τ) x by rw [← deriv_L_defect hx]; ring]
  exact (L_joint hx).slice.differentiableAt.hasDerivAt

lemma ne_of_off (hx : x ∉ lat τ) : x ≠ 0 := fun e => hx (e ▸ (lat τ).zero_mem)

/-- Kronecker function. -/
def kron (τ : ℍ) (x w : ℂ) := theta τ (x + w) / (theta τ x * theta τ w)

namespace Kron

lemma joint (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))

lemma symm (τ : ℍ) (x w : ℂ) : kron τ x w = kron τ w x := by
  rw [kron, kron, add_comm x, mul_comm]

lemma one (τ : ℍ) (x w : ℂ) : kron τ (x+1) w = kron τ x w := by
  simp [kron, add_right_comm x 1 w, theta_one]

lemma tau (τ : ℍ) (x w : ℂ) : kron τ (x+τ) w = ex (-w) * kron τ x w := by
  rw [kron, add_right_comm x _ w, theta_tau, theta_tau, ← sub_sub,
    sub_eq_add_neg _ w, ex_add, ← neg_mul, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)), mul_div_assoc]
  rfl

def hat (τ : ℍ) (w x : ℂ) :=
  theta τ (x+w) / (thetaUnit τ x * theta τ w)

def reg (τ : ℍ) (w : ℂ) := dslope (hat τ w) 0

lemma hat_zero (hw : w ∉ lat τ) : hat τ w 0 = 1 := by
  simp [hat, thetaUnit_zero, theta_ne hw]

lemma hat_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))

lemma hat_div (τ : ℍ) (x w : ℂ) : kron τ x w = hat τ w x / x := by
  rw [kron, theta_factor τ x, mul_assoc, hat, div_div, mul_comm x]

lemma reg_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (reg τ w) 0 := ana_dslope (hat_ana hw)

lemma reg_zero (hw : w ∉ lat τ) : reg τ w 0 = L τ w := by
  have e := L0_zero τ
  rw [L0, thetaUnit_zero, div_one] at e
  have d := (deriv_theta (τ := τ) (z := 0+w) (by simpa)).comp_add_const 0 w
  rw [reg, dslope_same]
  refine (d.div (((joint_thetaUnit τ).slice.differentiableAt.hasDerivAt).mul_const (theta τ w))
    (by simp [thetaUnit_zero, theta_ne hw])).deriv.trans ?_
  rw [e]
  simp [thetaUnit_zero]
  have := theta_ne hw
  field_simp

lemma regular (hx : x ≠ 0) (hw : w ∉ lat τ) : kron τ x w = 1/x + reg τ w x := by
  have e := sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero, smul_eq_mul, hat_zero hw] at e
  rw [hat_div, reg]
  field_simp
  linear_combination -e

def d (τ : ℍ) (x w : ℂ) := deriv (kron τ x) w

lemma hasDeriv (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt

lemma hasDeriv_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (fun z => kron τ z w) (d τ w x) x := by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx

lemma d_eq (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ x w = deriv (theta τ) (x+w) / (theta τ x * theta τ w) - L τ w * kron τ x w := by
  have he := ((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he, kron]
  have := theta_ne hx; have := theta_ne hw
  field_simp

lemma d_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ w x = d τ x w + (L τ w - L τ x) * kron τ x w := by
  rw [d_eq hx hw, d_eq hw hx, symm τ w x, add_comm w x, mul_comm (theta _ w)]
  ring

lemma d_log (hx : x ∉ lat τ) (hw : w ∉ lat τ) (hs : x+w ∉ lat τ) :
    d τ x w = (L τ (x+w) - L τ w) * kron τ x w := by
  rw [d_eq hx hw, (deriv_theta hs).deriv, kron]
  ring

lemma d_one (τ : ℍ) (x w : ℂ) : d τ (x+1) w = d τ x w := by
  unfold d; rw [show kron τ (x+1) = _ from funext (one τ x)]

lemma d_tau (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ (x+τ) w = ex (-w) * (d τ x w - tatePeriod * kron τ x w) := by
  have he := ((ex_deriv _).comp w (hasDerivAt_id' w).neg).mul (hasDeriv hx hw)
  rw [(hasDeriv (off_add hx (tau_mem τ)) hw).unique
    (he.congr_of_eventuallyEq (.of_forall (tau τ x)))]
  dsimp
  ring

lemma d_regular (hw : w ∉ lat τ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = deriv (L τ) w ∧
      (fun t => d τ t w) =ᶠ[𝓝[≠] 0] f := by
  let g (t : ℂ) := dslope (L τ) w (t+w)
  have hg : AnalyticAt ℂ g 0 :=
    (show AnalyticAt ℂ (dslope (L τ) w) (0+w) by simpa using ana_dslope (L_joint hw).slice).comp (f := (· + w))
      (analyticAt_id.add analyticAt_const)
  refine ⟨_,hg.mul (hat_ana hw), by simp [g, hat_zero hw],?_⟩

  filter_upwards [punct_off (stdPair τ) 0,
    (punct_add 0 w).eventually (punct_off (stdPair τ) _)] with t ht hs
  rw [d_log ht hw hs, ← sub_smul_dslope, add_sub_cancel_right, smul_eq_mul, hat_div]
  dsimp only [Pi.mul_apply,g]
  have := ne_of_off ht
  field_simp

private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]

/-- Product at opposite arguments. -/
lemma prod_neg (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x := by
  let f t := kron τ t w * kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl : p ∈ lat τ) (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
      Per f p := .of_periodic fun t => by
    unfold f; rw [per_X hl t, neg_add, ← sub_eq_add_neg, kron_shift _ _ _ _ _ _ h]
  have h1 := hp 1 1 (one_lat τ) fun t => by rw [one,one_mul]
  have hτ := hp _ _ (tau_mem τ) fun t => tau τ t w
  have hf t (ht : t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)

  have h0 : ExtHol f 0 := by
    have hg : AnalyticAt ℂ (fun t => reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t := reg τ w (-t) - reg τ w t
    have ha : AnalyticAt ℂ (dslope r 0) 0 := ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_, (ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have he : dslope r 0 t = (reg τ w (-t) - reg τ w t) / t := by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he, regular ht hw, regular (neg_ne_zero.mpr ht) hw, expand_X]
    field_simp
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L := stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt, fill_apply (hf _ hw).continuousAt] at e
  have hzero : kron τ (-w) w = 0 := by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e

private lemma ext_symmetric {c : ℂ} {f : ℂ → ℂ} (hτ : Per f τ) (h1 : Per f 1)
    (h0 : ExtHol f 0) (hs : ∀ t, f (c-t) = f t)
    (hf : ∀ t, t ∉ lat τ → c-t ∉ lat τ → AnalyticAt ℂ f t) :
    ∀ t, ExtHol f t := by
  have h t (ht : t ∈ lat τ) : ExtHol f t :=
    (Per.lattice hτ h1 ht).neg.translate (by simpa)
  intro t
  by_cases ht : t ∈ lat τ
  · exact h t ht
  by_cases hct : c-t ∈ lat τ
  · exact ((h _ hct).comp (g := (c-·)) (by fun_prop)
      (punct_inj (by fun_prop) sub_right_injective)).congr (.of_forall hs)
  exact .analytic (hf _ ht hct)

/-- Insertion identity, the edge `x+y` having been split at a new vertex. -/
lemma insert (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ y w = (L τ x + L τ y) * kron τ (x+y) w - d τ (x+y) w := by
  obtain ⟨c,rfl⟩ : ∃ c, y = c-x := ⟨x+y, by abel⟩
  rw [add_sub_cancel] at hs ⊢
  let f t := kron τ t w * kron τ (c-t) w - (L τ t + L τ (c-t)) * kron τ c w
  have sym t : f (c-t) = f t := by unfold f; rw [sub_sub_cancel, mul_comm, add_comm]
  have hp (p a b : ℂ) (hK : ∀ t, kron τ (t+p) w = a * kron τ t w)
      (hL : ∀ t, t ∉ lat τ → L τ (t+p) = L τ t - b) :
      Per f p := by
    intro u
    have ht : Tendsto (fun t => c-t-p) (𝓝[≠] u) (𝓝[≠] (c-u-p)) :=
      (punct_sub _ _).comp (punct_inj (by fun_prop) sub_right_injective)
    filter_upwards [punct_off (stdPair τ) u, ht.eventually (punct_off (stdPair τ) _)]
      with t ht hct
    have e := hL _ hct
    rw [sub_add_cancel] at e
    unfold f
    rw [← sub_sub, kron_shift _ _ _ _ _ _ hK, hL _ ht, e]; ring
  have hτ := hp _ _ _ (fun t => tau τ t w) (fun _ => L_tau)
  have h1 := hp 1 1 0 (fun t => by rw [one,one_mul]) (fun t ht => by rw [L_one ht,sub_zero])
  let k t := kron τ (c-t) w
  have hk t (ht : c-t ∉ lat τ) : AnalyticAt ℂ k t :=
    (joint ht hw).transp.slice.comp (analyticAt_const.sub analyticAt_id)
  have hl t (ht : c-t ∉ lat τ) : AnalyticAt ℂ (fun t => L τ (c-t)) t :=
    (L_joint ht).slice.comp (analyticAt_const.sub analyticAt_id)
  have hf t (ht : t ∉ lat τ) (hct : c-t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul (hk t hct)).sub
      (((L_joint ht).slice.add (hl t hct)).mul analyticAt_const)
  have hc : c-0 ∉ lat τ := by simpa
  let g t := reg τ w t * k t + dslope k 0 t - (L0 τ t + L τ (c-t)) * kron τ c w
  have hg : AnalyticAt ℂ g 0 :=
    (((reg_ana hw).mul (hk _ hc)).add (ana_dslope (hk _ hc))).sub
      (((L0_joint τ).slice.add (hl _ hc)).mul analyticAt_const)
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with t ht
    have hn := ne_of_off ht
    have e := sub_smul_dslope k 0 t
    rw [sub_zero, smul_eq_mul, show k 0 = kron τ c w by simp [k]] at e
    unfold f g
    rw [regular hn hw, L_regular ht]
    change (_ + _) * k t - _ = _
    field_simp
    linear_combination -e
  have dg : g 0 = -d τ c w := by
    have dk := ((hasDeriv_swap hc hw).comp (h := (c-·)) 0 ((hasDerivAt_id' (0 : ℂ)).const_sub c))
    have dk' : deriv k 0 = -d τ w c := by
      simpa using! dk.deriv
    unfold g
    rw [dslope_same, dk', d_swap hs hw, reg_zero hw, sub_zero, L0_zero,
      show k 0 = kron τ c w by simp [k]]
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_symmetric hτ h1 ⟨_,hg,eq⟩ sym hf) x 0
  rw [fill_apply (hf _ hx hy).continuousAt, fill_of_eq hg.continuousAt eq, dg] at e
  exact sub_eq_iff_eq_add'.mp e

end Kron

/-! ### Addition -/

namespace Chord

/-- The slope through the points at x, y. -/
def m (τ : ℍ) (x y : ℂ) := 2 * (L τ (x+y) - L τ x - L τ y)

lemma symm (τ : ℍ) (x y : ℂ) : m τ x y = m τ y x := by
  rw [m,m,add_comm x]; ring

open Kron

lemma slope (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] x - ℘'[stdPair τ] y =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] y) := by
  have hn := off_neg hy
  have dx := ((hasDeriv hy hx).mul (hasDeriv hn hx)).unique
    (((deriv_X hx).sub_const _).congr_of_eventuallyEq ((off_lat hx).mono fun _ => prod_neg hy))
  have dy := ((hasDeriv_swap hy hx).mul
    ((hasDeriv_swap hn hx).comp y (hasDerivAt_id' y).neg)).unique
    (((deriv_X hy).const_sub _).congr_of_eventuallyEq ((off_lat hy).mono fun _ ht => prod_neg ht hx))
  rw [← prod_neg hy hx,←dx,sub_eq_add_neg,←dy,d_swap hn hx,d_swap hy hx,
    d_log hy hx (add_comm x y ▸ hs),L_neg hy,add_comm y x,m]
  dsimp
  ring

lemma dm (hx : x ∉ lat τ) (hs : x+y ∉ lat τ) :
    HasDerivAt (fun t => m τ t y) (2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y))) x := by
  convert! ((((hasDeriv_L hs).comp_add_const x y).sub (hasDeriv_L hx)).sub_const (L τ y)).const_mul 2 using 1
  ring

lemma tangent (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    6 * ℘[stdPair τ] x ^ 2 - (stdPair τ).g₂ / 2 =
      2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) * (℘[stdPair τ] x - ℘[stdPair τ] y) +
        m τ x y * ℘'[stdPair τ] x := by
  refine ((deriv_Y hx).sub_const (℘'[stdPair τ] y)).unique
    (((dm hx hs).mul ((deriv_X hx).sub_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [off_lat hx, (continuousAt_id.add continuousAt_const).eventually (off_lat hs)]
    with t ht hty
  exact slope ht hy hty

private lemma X_add_aux (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  have d := tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x, symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d + m τ x y * slope hx hy hs) / 4

lemma X_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  refine (fill_apply (f := fun t => ℘[stdPair τ] (t+y)) (x := x)
    ((deriv_X hs).comp_add_const x y).continuousAt).symm.trans ?_
  refine fill_of_eq (g := fun t => m τ t y ^ 2 / 4 - ℘[stdPair τ] t - ℘[stdPair τ] y) ?_ ?_
  · exact ((((dm hx hs).continuousAt.pow 2).div_const 4).sub (ana_X hx).continuousAt).sub
      continuousAt_const
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x y).eventually (punct_off (stdPair τ) _),
    (punct_sub x y).eventually (punct_off (stdPair τ) _)] with t ht h₁ h₂
  exact X_add_aux ht hy h₁ fun e => (X_eq_iff ht hy).mp e |>.elim h₂ h₁

lemma Y_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] (x+y) =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) - ℘'[stdPair τ] x := by
  have e : x + -(x+y) = -y := by abel
  have hm : m τ x (-(x+y)) = m τ x y := by
    rw [m,m,e,L_neg hy,L_neg hs]
    ring
  rw [← hm, ← weierstrassP_neg _ (x+y), ← slope hx (off_neg hs) (by rw [e]; exact off_neg hy),
    derivWeierstrassP_neg]
  ring

end Chord

structure IsChord (p x y x' y' x'' y'' m : ℂ) : Prop where
  slope : y - y' = m * (x - x')
  tangent : x = x' → 6 * x ^ 2 - p / 2 = m * y
  X : x'' = m^2 / 4 - x - x'
  Y : y'' = m * (x - x'') - y

lemma IsChord.scale {p x y x' y' x'' y'' m a : ℂ}
    (h : IsChord p x y x' y' x'' y'' m) (ha : a ≠ 0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope := by rw [← sub_div, h.slope, ← sub_div]; ring
  tangent he := by
    have := h.tangent ((div_left_inj' (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm := ring) this / a^4
  X := by rw [h.X]; ring
  Y := by rw [h.Y]; ring

variable {S : PeriodPair}

lemma exists_chord (hx : x ∉ S.lattice) (hy : y ∉ S.lattice) (hs : x+y ∉ S.lattice) :
    ∃ m, IsChord S.g₂ (℘[S] x) (℘'[S] x) (℘[S] y) (℘'[S] y) (℘[S] (x+y)) (℘'[S] (x+y)) m := by
  obtain ⟨τ,a,h⟩ := exists_scale_std S
  obtain ⟨x,rfl⟩ : ∃ t, x = a*t := ⟨_,(mul_div_cancel₀ x h.ne).symm⟩
  obtain ⟨y,rfl⟩ : ∃ t, y = a*t := ⟨_,(mul_div_cancel₀ y h.ne).symm⟩
  rw [← mul_add] at hs ⊢
  rw [h.mem] at hx hy hs
  simp_rw [h.X,h.Y,h.g₂]
  refine ⟨_, IsChord.scale ⟨Chord.slope hx hy hs, fun e => ?_,
    Chord.X_add hx hy hs, Chord.Y_add hx hy hs⟩ h.ne⟩
  rw [Chord.tangent hx hy hs, e, sub_self, mul_zero, zero_add]

lemma punct_X (hy : y ∉ S.lattice) (x) :
    ∀ᶠ t in 𝓝[≠] x, ℘[S] t ≠ ℘[S] y := by
  filter_upwards [punct_off S x,
    (punct_add x y).eventually (punct_off S _),
    (punct_sub x y).eventually (punct_off S _)] with t ht h₁ h₂ e
  exact (X_eq_iff ht hy).mp e |>.elim h₂ h₁

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
