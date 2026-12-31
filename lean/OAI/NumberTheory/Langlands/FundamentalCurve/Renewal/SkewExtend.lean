module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SkewOp
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Extending the skew pairing (fc:probes:independent)

On a dense set of points (`v x`), construct an anti-linear skew contraction from
a skew pairing. To go from internal to external norm bounds, we need only the
operation of averaging a mark with one independent copy: this halves the defect
while keeping all external pairings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open scoped ComplexConjugate InnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem extend_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {v : X → E} (hv : DenseRange v) (f : X → F)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖f x‖ ≤ K * ‖v x‖)
    (hsub : ∀ x y, ∃ z, v z = v x - v y ∧ f z = f x - f y)
    (hI : ∀ x, ∃ z, v z = Complex.I • v x ∧ f z = Complex.I • f x) :
    ∃ g : E →L[ℂ] F, ‖g‖ ≤ K ∧ ∀ x, g (v x) = f x := by
  let f' (x : Set.range v) := f x.property.choose
  have hdist (x y) : dist (f x) (f y) ≤ K * dist (v x) (v y) := by
    obtain ⟨z, hvz, hfz⟩ := hsub x y
    rw [dist_eq_norm, dist_eq_norm, ← hfz, ← hvz]
    exact h z
  have hl : LipschitzWith ⟨K, hK⟩ f' := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [x.property.choose_spec, y.property.choose_spec] using!
      hdist x.property.choose y.property.choose
  let g := Dense.extend hv f'
  have hc : Continuous g := (Dense.lipschitzWith_extend hv hl).continuous
  have hg (x) : g (v x) = f x := by
    let t : Set.range v := ⟨v x, x, rfl⟩
    refine (Dense.extend_eq hv hl.continuous t).trans (dist_le_zero.mp ?_)
    refine (hdist t.property.choose x).trans ?_
    rw [t.property.choose_spec]; change K * dist (v x) (v x) ≤ 0; simp
  have hs (x y) : g (x - y) = g x - g y := by
    induction x,y using hv.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h a b =>
        obtain ⟨z, hvz, hfz⟩ := hsub a b
        rw [← hvz, hg, hg, hg, hfz]
  have hi (x) : g (Complex.I • x) = Complex.I • g x :=
    hv.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
      obtain ⟨z, hvz, hfz⟩ := hI a
      rw [← hvz, hg, hg, hfz]
  let g' := AddMonoidHom.ofMapSub g hs
  have hr (c : ℝ) (x) : g ((c:ℂ) • x) = (c:ℂ) • g x := by
    simpa only [Complex.coe_smul] using! map_real_smul g' hc c x
  have ha (x y) : g (x+y) = g x + g y := map_add g' x y
  have hm (c : ℂ) (x) : g (c • x) = c • g x := by
    conv => lhs; rw [← Complex.re_add_im c, add_smul, mul_smul, ha, hr, hr, hi]
    rw [← mul_smul, ← add_smul, Complex.re_add_im]
  let G : E →L[ℂ] F := ⟨⟨g', hm⟩, hc⟩
  refine ⟨G, G.opNorm_le_bound hK ?_, hg⟩
  change ∀ x, ‖g x‖ ≤ _
  intro x
  exact hv.induction_on x (isClosed_le hc.norm (by fun_prop)) fun a => by rw [hg]; exact h a

/-- A bounded skew pairing on the dense marks, compatible with subtraction and `i`. -/
theorem exists_skewOp_of_bdd [CompleteSpace E] {v : X → E} (hv : DenseRange v)
    (p : X → X → ℂ)
    (hskew : ∀ x y, p x y = -p y x)
    (h : ∀ x y, ‖p x y‖ ≤ ‖v x‖ * ‖v y‖)
    (hsub : ∀ y y', ∃ z, v z = v y - v y' ∧ ∀ x, p x z = p x y - p x y')
    (hI : ∀ y, ∃ z, v z = Complex.I • v y ∧ ∀ x, p x z = Complex.I * p x y) :
    ∃ s : SkewOp E, ∀ x y, s.omega (v x) (v y) = p x y := by
  have row (x) : ∃ g : E →L[ℂ] ℂ, ‖g‖ ≤ ‖v x‖ ∧ ∀ y, g (v y) = p x y := by
    apply extend_linear hv (p x) (norm_nonneg _) (h x)
    · intro a b; obtain ⟨z,hv',hp⟩ := hsub a b; exact ⟨z,hv',hp x⟩
    · intro a; obtain ⟨z,hv',hp⟩ := hI a; exact ⟨z,hv',hp x⟩
  choose g hg hg' using row
  have hcol (x y) : g x (v y) = -p y x := (hg' ..).trans (hskew ..)
  have ext {f g : E →L[ℂ] ℂ} (he : ∀ y, f (v y) = g (v y)) : f = g := by
    ext x : 1
    exact hv.induction_on x (isClosed_eq f.continuous g.continuous) he
  obtain ⟨Ω, hΩ, hΩ'⟩ : ∃ Ω : E →L[ℂ] E →L[ℂ] ℂ, ‖Ω‖ ≤ 1 ∧ ∀ x, Ω (v x) = g x := by
    apply extend_linear hv g zero_le_one (by simpa using hg)
    · intro a b; obtain ⟨z,hv',hp⟩ := hsub a b
      refine ⟨z,hv',ext fun y => ?_⟩
      simp only [sub_apply, hcol, hp]
      ring
    · intro a; obtain ⟨z,hv',hp⟩ := hI a
      refine ⟨z,hv',ext fun y => ?_⟩
      simp only [smul_apply, hcol, hp, smul_eq_mul]
      ring
  let d := (InnerProductSpace.toDual ℂ E).symm
  let J := d.toContinuousLinearEquiv.toContinuousLinearMap.comp Ω
  have hn (x) : ‖J x‖ ≤ ‖x‖ := (d.norm_map (Ω x)).le.trans <|
    (Ω.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hΩ (norm_nonneg x))
  have he (x y) : ⟪J (v x), v y⟫_ℂ = p x y := by
    change ⟪(InnerProductSpace.toDual ℂ E).symm (Ω (v x)), _⟫_ℂ = _
    rw [InnerProductSpace.toDual_symm_apply, hΩ', hg']
  exact ⟨⟨J, hv.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (by simpa only [he]), hn⟩, he⟩

private theorem improve {L r Q : X → ℝ} (h : ∀ x, L x ≤ Q x)
    (hmean : ∀ x, ∃ z, r z = r x ∧ L z = L x ∧ Q z ≤ (Q x + r x)/2)
    (x) : L x ≤ r x := by
  have bound (n : ℕ) (x) : n * (L x - r x) ≤ Q x - L x := by
    induction n generalizing x with
    | zero => simpa using sub_nonneg.mpr (h x)
    | succ n ih =>
      obtain ⟨z, hr, hL, hq⟩ := hmean x
      have := ih z
      rw [hr, hL] at this
      have h0 := h z
      rw [hL] at h0
      push_cast; linarith
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt ((Q x - L x)/(L x - r x))
  exact (bound n x).not_gt ((div_lt_iff₀ (sub_pos.mpr hc)).mp hn)

omit [InnerProductSpace ℂ E] in
/-- Defect removal: internal norm bound suffices if energies can be averaged. -/
theorem external_bound (p : X → X → ℂ) (v : X → E) (Q : X → ℝ)
    (hQ : ∀ x, 0 ≤ Q x)
    (hskew : ∀ x y, p x y = -p y x)
    (h : ∀ x y, ‖p x y‖^2 ≤ Q x * Q y)
    (hmean : ∀ y, ∃ z, v z = v y ∧ (∀ x, p x z = p x y) ∧ Q z ≤ (Q y + ‖v y‖^2)/2)
    (x y) :
    ‖p x y‖ ≤ ‖v x‖ * ‖v y‖ := by
  have better (x) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ y, ‖p x y‖^2 ≤ c * Q y) (y) :
      ‖p x y‖^2 ≤ c * ‖v y‖^2 := by
    refine improve (r := fun y => c * ‖v y‖^2) hb ?_ y
    intro y
    obtain ⟨z,hv,hp,hq⟩ := hmean y
    exact ⟨z, by rw [hv], by rw [hp], by linarith [mul_le_mul_of_nonneg_left hq hc]⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine better x _ (sq_nonneg _) ?_ y
  intro z
  rw [hskew, norm_neg, mul_comm]
  exact better z _ (hQ z) (h z) x

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
