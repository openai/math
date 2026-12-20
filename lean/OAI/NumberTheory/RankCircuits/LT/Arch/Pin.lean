module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Probe

/-!
# Pinning a spherical Whittaker function
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Pin

/-- A strong maximum principle on a ray: if nonnegative local maxima
force local constancy, then going backwards one cannot decrease once
starting nonnegative. -/
lemma no_return {f : ℝ → ℝ} (fc : Continuous f) (ft : Tendsto f atTop (𝓝 0))
    (peak : ∀ x, 0 ≤ f x → (∀ᶠ y in 𝓝 x, f y ≤ f x) → ∀ᶠ y in 𝓝 x, f y = f x)
    {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ f b) : f b ≤ f a := by
  obtain ⟨x,hx,m⟩ : ∃ x ∈ Ici a, IsMaxOn f (Ici a) x := by
    by_cases h : ∃ t, a ≤ t ∧ 0 < f t
    · obtain ⟨t,ht,tp⟩ := h
      obtain ⟨u,hu⟩ := eventually_atTop.mp (ft.eventually (eventually_lt_nhds tp))
      have tu : t < u := lt_of_not_ge fun h ↦ (hu t h).false
      obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn (s := Icc a u)
        ⟨t,ht,tu.le⟩ fc.continuousOn
      refine ⟨x,hx.1, fun y hy ↦ ?_⟩
      rcases le_total y u with h | h
      · exact m ⟨hy,h⟩
      · exact (hu y h).le.trans (m ⟨ht,tu.le⟩)
    · push Not at h
      exact ⟨b,hab, fun y hy ↦ (h y hy).trans hb⟩
  obtain ⟨y,⟨⟨hy,yx⟩,e⟩,l⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq fc continuous_const)).exists_isMinOn
      (s := Icc a x ∩ {y | f y = f x}) ⟨x,⟨hx,le_rfl⟩,rfl⟩ continuousOn_id
  change f y = f x at e
  have bnd : f b ≤ f y := e.symm ▸ m hab
  rcases hy.eq_or_lt with h|h
  · rwa [h]
  · have p := peak y (hb.trans bnd) ((eventually_gt_nhds h).mono fun z hz ↦
      (m hz.le).trans (le_of_eq e.symm))
    obtain ⟨z,⟨fz,hz⟩,zy⟩ := (show ∀ᶠ z in 𝓝[<] y, (f z = f y ∧ a < z) ∧ z < y from
      (eventually_nhdsWithin_of_eventually_nhds (p.and (eventually_gt_nhds h))).and
        self_mem_nhdsWithin).exists
    exact False.elim <| zy.not_ge (l ⟨⟨hz.le,zy.le.trans yx⟩,fz.trans e⟩)

def d (x : ℝ) : GL2 ℂ := tri 0 x 0

@[fun_prop] lemma continuous_d : Continuous d := by unfold d; fun_prop

def flip : GL2 ℂ := diagA (-1)

lemma flip_mem : flip ∈ orth ℂ := orth_diagA _ (by simp)

lemma flip_tri (z t : ℝ) (u) :
    flip * tri z t u = tri z t (-u) * flip := by
  ext <;> simp [flip,tri_a,tri_b,tri_c,tri_d]

lemma d_tri (x z t : ℝ) (u) : d x * tri z t u = tri z (x+t) u := by simp [d,tri_mul]

lemma globe_d (x : ℝ) : globe (d x) = Real.exp (x/2) := by
  simpa [d] using globe_tri 0 x (0:ℂ) (one_mem _)

structure Good (ψ : AddChar ℂ ℂ) (W : GL2 ℂ → ℂ) : Prop where
  psi : Continuous ψ
  norm (x) : ‖ψ x‖ = 1
  cont : Continuous W
  bound : ∃ C, ∀ g, ‖W g‖ ≤ C
  uni (u g) : W (upper u * g) = ψ u * W g
  center (z g) : W (scalar (ray ℂ z) * g) = W g
  fixed (h : Knob) : h.complex.act W = W

variable {ψ : AddChar ℂ ℂ} {W : GL2 ℂ → ℂ}

def ratio (W : GL2 ℂ → ℂ) (c : ℂ) (x : ℝ) : ℝ :=
  (c * W (d x)).re / Real.exp (x/2)

namespace Good
variable (h : Good ψ W)
include h

lemma rotate (g : GL2 ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) : W (g*k) = W g := by
  obtain ⟨b⟩ := knobs_exist
  rw [← h.fixed b, b.complex_act_rotate h.cont _ hk]

lemma triangular (z t : ℝ) (u) :
    W (tri z t u) = ψ ((ray ℂ t : ℂ) * u) * W (d t) := by
  have e : tri z t u = upper ((ray ℂ t : ℂ) * u) * (scalar (ray ℂ z) * d t) := by
    simp [d, scalar_mul_tri, upper_mul_tri, ray_neg]
  rw [e, h.uni, h.center]

lemma ratio_cont (c) : Continuous (ratio W c) :=
  (Complex.continuous_re.comp (continuous_const.mul (h.cont.comp continuous_d))).div
    (by fun_prop) (fun _ ↦ Real.exp_ne_zero _)

lemma ratio_top (c) : Tendsto (ratio W c) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound
  have t : Tendsto (fun x : ℝ ↦ Real.exp (x/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  refine squeeze_zero_norm' (.of_forall fun x ↦ ?_) (t.const_div_atTop (‖c‖*C))
  rw [Real.norm_eq_abs, ratio, abs_div, abs_of_pos (Real.exp_pos _)]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr; exact hC _

lemma peak (c : ℂ) (x : ℝ) (hx : 0 ≤ ratio W c x)
    (hp : ∀ᶠ y in 𝓝 x, ratio W c y ≤ ratio W c x) :
    ∀ᶠ y in 𝓝 x, ratio W c y = ratio W c x := by
  let F := fun g ↦ (ratio W c x : ℂ) * globe (d x * g) -
    (c/2) * (W (d x * g) + W (d x * flip * g))
  have gw := continuous_globe
  have cw := h.cont
  have fc : Continuous F := by unfold F; fun_prop
  have form (z t : ℝ) (u) (k) (hk : k ∈ orth ℂ) :
      (F (tri z t u * k)).re = (ratio W c x -
        (ψ ((ray ℂ (x+t) : ℂ) * u)).re * ratio W c (x+t)) * Real.exp ((x+t)/2) := by
    unfold F
    rw [← mul_assoc (d x), d_tri, globe_tri _ _ _ hk, h.rotate _ hk,
      ← mul_assoc, h.rotate _ hk, mul_assoc, flip_tri, ← mul_assoc,
      d_tri, h.rotate _ flip_mem, h.triangular, h.triangular, mul_neg,
      ψ.map_neg_eq_inv, Complex.inv_eq_conj (h.norm _), ← add_mul, Complex.add_conj]
    have e (r : ℝ) (z : ℂ) : (c/2) * (((2*r : ℝ):ℂ) * z) = (r:ℂ) * (c*z) := by
      push_cast; ring
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
      sub_mul, mul_assoc _ (ratio W c (x+t))]
    unfold ratio
    rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  have axis (t : ℝ) :
      (F (d t)).re = (ratio W c x - ratio W c (x+t)) * Real.exp ((x+t)/2) := by
    simpa [d] using form 0 t 0 1 (one_mem _)
  have zero (b : Knob) : (sphere.out b F).re = 0 := by
    have : sphere.out b F = F 1 := by
      change b.complex F = _
      unfold F
      rw [Amp.eval_sub _ (by fun_prop) (by fun_prop),
        Amp.eval_left _ _ (by fun_prop), Amp.eval_left _ _ (by fun_prop),
        Amp.eval_add _ (by fun_prop) (by fun_prop), ← Amp.act_eq, ← Amp.act_eq,
        ← Amp.act_eq, b.globe_fixed, h.fixed]
      simp only [mul_one]
    rw [this, ← show d 0 = 1 from tri_zero, axis, add_zero, sub_self, zero_mul]
  let cosine := fun p : ℝ × ℂ ↦ (ψ ((ray ℂ (x+p.1) : ℂ) * p.2)).re
  have local_le : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,0), cosine p * ratio W c (x+p.1) ≤ ratio W c x := by
    have cs : Continuous cosine :=
      Complex.continuous_re.comp (h.psi.comp
        ((Units.continuous_val.comp (ray_continuous.comp (continuous_const.add continuous_fst))).mul
          continuous_snd))
    have tx : Tendsto (fun p : ℝ × ℂ ↦ x+p.1) (𝓝 (0,0)) (𝓝 x) := by
      simpa using! ((continuous_const (y := x)).add continuous_fst).tendsto (0,(0:ℂ))
    filter_upwards [cs.continuousAt.eventually
      (eventually_gt_nhds (show 0 < cosine (0,0) by simp [cosine])), tx.eventually hp]
      with p cp hy
    have le : cosine p ≤ 1 := (Complex.re_le_norm _).trans_eq (h.norm _)
    exact (mul_le_mul_of_nonneg_left hy cp.le).trans (mul_le_of_le_one_left hx le)
  have tube := tri_tube _ local_le
  have b : ∀ᶠ v in 𝓝 (2:ℝ), ∀ g ∈ pos ℂ, radial g = v → 0 ≤ (sphere.α g * F g).re := by
    filter_upwards [tube] with v hv g hg e
    obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
    rw [radial_mul_orth _ hk.1] at e
    rw [show sphere.α _ = 1 from rfl, one_mul, form _ _ _ _ hk.1]
    exact mul_nonneg (sub_nonneg.mpr (hv _ _ _ e)) (Real.exp_pos _).le
  have p := sphere_rich.probe F fc zero 2 le_rfl b
  have t : Tendsto (fun y ↦ radial (d (y-x))) (𝓝 x) (𝓝 2) := by
    have t : Continuous (fun y ↦ radial (d (y-x))) := radial_continuous.comp (by fun_prop)
    simpa [d,tri_zero,radial_one] using t.tendsto x
  filter_upwards [t.eventually p] with y py
  have r := py (d (y-x)) (depth_tri ..) rfl
  change (1 * F _).re = 0 at r
  rw [one_mul, axis, add_sub_cancel] at r
  exact (sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (Real.exp_ne_zero _))).symm

lemma zero_axis (h0 : W 1 = 0) (x : ℝ) : W (d x) = 0 := by
  by_contra hx
  let c := (Real.exp (x/2) : ℂ) / W (d x)
  have eq : ratio W c x = 1 := by
    unfold ratio c
    rw [div_mul_cancel₀ _ hx, Complex.ofReal_re, div_self (Real.exp_ne_zero _)]
  have eq0 (c) : ratio W c 0 = 0 := by simp [ratio, d, tri_zero, h0]
  rcases le_total 0 x with l|l
  · have b := no_return (h.ratio_cont c) (h.ratio_top c) (h.peak c) l (eq.symm ▸ zero_le_one)
    rw [eq, eq0] at b
    norm_num at b
  · have b := no_return (h.ratio_cont (-c)) (h.ratio_top (-c)) (h.peak (-c)) l (eq0 _).ge
    have : ratio W (-c) x = -1 := by simp only [← eq, ratio, neg_mul, Complex.neg_re, neg_div]
    rw [eq0, this] at b
    linarith

lemma zero (h0 : W 1 = 0) : W = 0 := by
  funext g
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots (mem_pos_complex g)
  rw [h.rotate _ hk.1, h.triangular, h.zero_axis h0, mul_zero]
  rfl

end Good
end Pin

/-- A bounded spherical Whittaker vector with the spectral response of
the zero-parameter principal series is determined by its value at one. -/
theorem pin {ψ : AddChar ℂ ℂ} {W : GL2 ℂ → ℂ}
    (hc : Continuous ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    (hw : Continuous W) (hb : ∃ C, ∀ g, ‖W g‖ ≤ C)
    (hu : ∀ u g, W (upper u * g) = ψ u * W g)
    (hz : ∀ z g, W (scalar (ray ℂ z) * g) = W g)
    (hk : ∀ h : Knob, h.complex.act W = W)
    (h0 : W 1 = 0) : W = 0 :=
  Pin.Good.zero (ψ := ψ) ⟨hc,hn,hw,hb,hu,hz,hk⟩ h0

end Arch
end OAI.NumberTheory.RankCircuits.LT
