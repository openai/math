module
public import OAI.NumberTheory.RankCircuits.EC.DiskMax

/-!
# Interpolation on standard disks

Any meromorphic coordinate with the right absolute value gives
a power series expansion on the disk. Only finite precision here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter

namespace Theta.Regular

variable {T : Theta} {d z S} {f : Z → ℂ}

lemma congr_pr (hf : T.Regular d z S f) {x y} (hx : x ∈ S) (hy : y ∈ S) (h : pr x = pr y) :
    f x = mult (x-y) y ^ d * f y := by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  apply mul_right_cancel₀ (e x hx).1
  rw [← (e x hx).2, hn.per.congr h,hb.per.congr h,(e y hy).2,zpow_add₀ (mult_ne _ _)]
  ring

lemma zero_iff (hf : T.Regular d z S f) {x y} (hx : x ∈ S) (hy : y ∈ S) (h : pr x = pr y) :
    f x = 0 ↔ f y = 0 := by rw [hf.congr_pr hx hy h,mul_eq_zero_iff_left (zpow_ne_zero _ (mult_ne _ _))]

lemma to_ell {s} (hf : T.Regular 0 0 (pr ⁻¹' s) f) : T.Ell s (fun P ↦ f P.up) :=
  hf.congr fun x hx ↦ by
    simpa using hf.congr_pr hx (by simpa [pr_up] using hx)
      (pr_up (pr x)).symm

end Theta.Regular

namespace Geo

variable (E : Geo) (w : World) [Mist.Ultra w.v] (good : E.slack w = 1)
  {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
  {L : Pt → ℂ} (hL : E.T.Ell {P | E.rho w P < r} L)
  (vL : ∀ P, E.rho w P < r → w.v (L P) = E.rho w P)

local notation "D" => Set.ofPred (fun P ↦ Model.rho E.toModel w P < r)

include good hr hr1 hL vL

lemma ell_mult {f} (hf : E.T.Ell D f) (h0 : f 0 = 0) :
    ∃ g, E.T.Ell D g ∧ ∀ P, E.rho w P < r → f P = L P * g P := by
  have z : (0:Z) ∈ pr ⁻¹' D := by
    change E.rho w (pr 0) < r
    simpa using hr
  obtain ⟨N,hN,eN⟩ := hf.regular.divide_sigma z (by simpa using h0)
  have zl : L (pr 0) = 0 := w.v.eq_zero.mp ((vL _ z).trans (by simp))
  obtain ⟨B,hB,eB⟩ := hL.regular.divide_sigma z zl
  have m x (hx : E.rho w (pr x) < r) (p : 0 < E.rho w (pr x)) :
      w.v (B x) / E.weight w (0-1) 0 x = 1 := by
    have a := vL _ hx
    rw [eB _ hx,map_mul,metric] at a
    rw [weight_zero,Int.cast_sub,Int.cast_zero,Int.cast_one,zero_sub,neg_one_mul]
    mist only [p,a,good]

  have n0 : B 0 ≠ 0 := by
    intro eq
    have := E.rim_neBot w hr hr1
    have mn : ∀ᶠ x in E.rim w r, w.v (B x) / E.weight w (0-1) 0 x ≤ 1 := by
      filter_upwards [E.rim_lt w r,E.rim_gt w hr] with x hx p
      exact (m x hx p).le
    obtain ⟨x,hx,p⟩ := ((E.rim_lt w r).and (E.rim_gt w hr)).exists
    mist only [E.schwarz w good hr hr1 hB eq mn hx,m x hx p,hx,hr]
  have nb x (hx : x ∈ pr ⁻¹' D) : B x ≠ 0 := by
    by_cases h : pr x = 0
    · exact (hB.zero_iff hx z (by simpa)).not.mpr n0
    mist +canonProp only [m x hx (E.rho_pos w h)]
  have ratio : E.T.Regular 0 0 (pr ⁻¹' D) (fun x ↦ N x / B x) := by simpa using hN.div hB nb
  refine ⟨_,ratio.to_ell,fun P hp ↦ ?_⟩
  have u : P.up ∈ pr ⁻¹' D := by simpa [pr_up,Set.mem_preimage]
  have n := eN _ u
  have b := eB _ u
  rw [pr_up] at n b
  rw [n,b,mul_assoc,mul_div_cancel₀ _ (nb _ u)]

lemma ell_step {f} (hf : E.T.Ell D f) {A : ℝ} (b : ∀ P, E.rho w P < r → w.v (f P) ≤ A) :
    ∃ g, E.T.Ell D g ∧ (∀ P, E.rho w P < r → w.v (g P) ≤ A / r) ∧
      ∀ P, E.rho w P < r → f P = f 0 + L P * g P := by
  obtain ⟨g,hg,e⟩ := E.ell_mult w good hr hr1 hL vL (hf.sub (E.T.ell_const (f 0))) (sub_self _)
  refine ⟨g,hg,fun P hp ↦ ?_, fun P hp ↦ sub_eq_iff_eq_add'.mp (e P hp)⟩
  obtain ⟨x,rfl⟩ := pr_surjective P
  have := E.rim_neBot w hr hr1
  obtain ⟨y,h,hy,p⟩ := ((E.rim_regular w good hg.regular hp).and
    ((E.rim_lt w r).and (E.rim_gt w hr))).exists
  have c := E.ell_lipschitz w good hr hr1 hf b hy (Q := 0) (by simpa)
  rw [e _ hy,map_mul,vL _ hy,sub_zero] at c
  mist only [p,h,c]

lemma ell_interp {f} (hf : E.T.Ell D f) {A : ℝ} (b : ∀ P, E.rho w P < r → w.v (f P) ≤ A)
    (n : ℕ) :
    ∃ c : ℕ → ℂ, (∀ i < n, w.v (c i) ≤ A / r ^ i) ∧
      ∀ P, E.rho w P < r →
        w.v (f P - ∑ i ∈ Finset.range n, c i * L P ^ i) ≤ A * (E.rho w P / r) ^ n := by
  induction n generalizing f A with
  | zero => exact ⟨0,by simp,by simpa⟩
  | succ n ih =>
    obtain ⟨g,hg,bg,e⟩ := E.ell_step w good hr hr1 hL vL hf b
    obtain ⟨c,bc,h⟩ := ih hg bg
    let c' : ℕ → ℂ
      | 0 => f 0
      | i+1 => c i
    refine ⟨c', ?_, fun P hp ↦ ?_⟩
    · rintro (_|i) hi
      · simpa [c'] using b 0 (by simpa)
      · simp only [c',pow_succ]
        mist only [bc i (by omega)]
    have u : (∑ i ∈ Finset.range (n+1), c' i * L P ^ i) =
        f 0 + L P * ∑ i ∈ Finset.range n, c i * L P ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp [c']
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [c',pow_succ]
        ring
    rw [u,e P hp,add_sub_add_left_eq_sub,←mul_sub,map_mul,vL _ hp,pow_succ]
    mist only [h P hp,hr]

end Geo
end OAI.NumberTheory.RankCircuits.EC
