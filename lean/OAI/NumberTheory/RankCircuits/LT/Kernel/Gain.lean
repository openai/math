module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Slip
public import OAI.NumberTheory.RankCircuits.LT.Holo.Laws

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped Pointwise

variable {D A : Amp (GL2 (Ade K))}

/-- Parabolic killing implies cuspidality of the image. -/
lemma Kills.cusp (h : Kills s D) {f : G → ℂ} (hc : Continuous f) (p : Periodic s f) :
    Cuspidal (D.act f) := by
  let F x t := f (upper t * x)
  let H := holoMean K
  let f₀ x := H (F x)
  have c x : Continuous (F x) := by unfold F; fun_prop
  have per x : HoloPeriodic (F x) := by
    intro a t
    unfold F
    rw [upper_add, mul_assoc, ← map_upper, p.main]
  have center z (h : ∀ x, f (scalar z * x) = f x) x :
      f₀ (scalar z * x) = f₀ x := by
    refine congrArg H (funext fun t => ?_)
    unfold F
    rw [← mul_assoc, ← (scalar_commute _ _).eq, mul_assoc, h]
  have kill : D.act f₀ = 0 := by
    apply h f₀ (H.continuous (by fun_prop))
    · intro u x
      calc
        _ = H (fun t => F x (u+t)) := by
          refine congrArg H (funext fun t => ?_)
          unfold F; rw [add_comm, upper_add, mul_assoc]
        _ = _ := holoMean_shift (c x) (per x) u
    · intro u x
      have main g : f (diagA (Ade.diagU u) * g) = f g := by
        have e := p.main (diagA u) g
        rw [map_diagA] at e
        exact e
      calc
        _ = H (fun t => F x (Ade.diag u⁻¹.val * t)) := by
          refine congrArg H (funext fun t => ?_)
          unfold F
          rw [← mul_assoc, through, mul_assoc, main, ← map_inv]
          rfl
        _ = _ := holoMean_scale (c x) (per x) u⁻¹.ne_zero
    · intro u
      refine center _ (fun x => ?_)
      have e := p.main (scalar u) x
      rw [map_scalar] at e
      exact e
    · exact center _ p.center
  intro x
  calc
    _ = H (fun t => D (fun g => F (x*g) t)) := by
      simp only [H, Amp.act_eq, F, mul_assoc]
    _ = D.act f₀ x := H.swap D (by unfold F; fun_prop)
    _ = 0 := by rw [kill]; rfl

lemma Kills.cusp_eigen (h : Kills s D) {f : G → ℂ} (hc : Continuous f) (p : Periodic s f)
    {t : ℂ} (ne : t ≠ 0) (e : D.act f = t • f) :
    Cuspidal f := by
  intro x
  have q := h.cusp hc p x
  simp only [e, Pi.smul_apply, smul_eq_mul] at q
  rw [Amp.eval_left _ _ (by fun_prop)] at q
  exact (mul_eq_zero.mp q).resolve_left ne

lemma DeckReady.gain (d : DeckReady s D) (a : A.Smooth) {r : ℝ} (p : Tempo s A r) :
    Tempo s (D*A) ((Real.exp s)⁻¹ * r) := by
  have : Fact (0 < s) := ⟨d.pos⟩
  let q := (Real.exp s)⁻¹
  have q0 : 0 < q := by unfold q; positivity
  have r0 := p.pos
  refine ⟨mul_pos q0 r0, fun C hC => ?_⟩
  obtain ⟨b,B,-,hb⟩ := (holoMean K).bounded
  obtain ⟨R,rPrice,L,hL,slide⟩ := d.sliding hC
  obtain ⟨M,m,before⟩ := p.bound _ (hC.mul hL)
  have b0 := hb.nonneg
  refine ⟨b*R*M, by positivity, fun n c hc y => ?_⟩

  -- Fix a column; convolution acts on it
  let x := rung K s n * c
  let f z := sheet s A z y
  have cf : Continuous f := continuous_sheet s A continuous_id continuous_const
  let f' := D.act f
  have cf' : Continuous f' := D.continuous_act cf
  have eqz z : sheet s (D*A) z y = f' z := sheet_left s a D z y
  have period : Periodic s f' := by
    intro γ z
    rw [← eqz, ← eqz]
    exact sheet_col s _ y γ z

  -- Sliding gives a gain q^n on upper differences
  have diff t : ‖f' x - f' (upper t * x)‖ ≤ R*q^n * (M*r^n) := by
    obtain ⟨g,γ,e,cost⟩ := slide n c hc t
    change x*g = _ at e
    rw [norm_sub_rev, ← period γ, ← e]
    have val : (Amp.point g * D - D).act f x = f' (x*g) - f' x := by
      rw [Amp.sub_act, Pi.sub_apply, Amp.mul_act _ _ cf,
        Amp.point_act _ (D.continuous_act cf)]
    rw [← val, Amp.act_eq]
    apply cost.le (cf.comp (continuous_const.mul continuous_id)) (by positivity)
    intro u hu
    change ‖f (rung K s n * c * u)‖ ≤ _
    rw [mul_assoc]
    exact before n _ (Set.mul_mem_mul hc hu) y

  -- Hence also on f'(x) itself by cuspidality
  have quiet : holoMean K (fun t => f' (upper t * x)) = 0 :=
    d.kills.cusp cf (sheet_col s A y) x
  have cshift : Continuous (fun t => f' (upper t * x)) :=
    cf'.comp (continuous_upper.mul continuous_const)
  have e : holoMean K (fun t => f' x - f' (upper t * x)) = f' x := by
    rw [Amp.eval_sub _ continuous_const cshift, holoMean_const, quiet, sub_zero]
  rw [eqz, ← e,
    show b*R*M*((Real.exp s)⁻¹*r)^n = b * (R*q^n*(M*r^n)) by unfold q; ring]
  exact hb.le (continuous_const.sub cshift) (by positivity)
    (fun t _ => diff t)

/-- All sufficiently high powers have bounded kernel sheet. -/
lemma DeckReady.eventually_soft (d : DeckReady s D) :
    ∀ᶠ m : ℕ in atTop, Soft s (D ^ m) := by
  have : Fact (0 < s) := ⟨d.pos⟩
  obtain ⟨r,p⟩ := tempo s D
  let q := (Real.exp s)⁻¹
  have rate (n : ℕ) :
      (D ^ (n+1)).Smooth ∧ Tempo s (D ^ (n+1)) (q^n * r) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, zero_add, pow_one]
      exact ⟨d.smooth,p⟩
    | succ n ih =>
      rw [pow_succ' D, pow_succ' q, mul_assoc]
      exact ⟨ih.1.mul_left _, d.gain ih.1 ih.2⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (Real.one_lt_exp_iff.mpr d.pos)
  have small : q^n * r ≤ 1 := by
    unfold q
    rw [inv_pow]
    exact (inv_mul_le_one₀ (by positivity)).mpr hn.le
  have a := (rate n).2.soft small (rate n).1
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  rw [← Nat.sub_add_cancel hm, pow_add]
  exact a.left _

end OAI.NumberTheory.RankCircuits.LT.Kernel
