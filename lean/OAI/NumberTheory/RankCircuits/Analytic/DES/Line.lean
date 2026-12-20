module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Landau
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Shadow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta PoleTest

private lemma find_disk (z : ℂ) (h : 1/2 < z.re) :
    ∃ x : ℝ, 1 < x ∧ ‖x - z‖ < x - 1/2 := by
  obtain ⟨x,hx,far⟩ := exists_gt (max (1:ℝ) (‖z‖^2 / (2*z.re-1))) |>.imp
    (fun _ hx => max_lt_iff.mp hx)
  rw [div_lt_iff₀ (by cash)] at far
  refine ⟨x,hx,(sq_lt_sq₀ (norm_nonneg _) (by cash)).mp ?_⟩
  rw [Complex.sq_norm,Complex.normSq_apply] at far ⊢
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  cash

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

private lemma finite_disk (x : ℝ) :
    Set.Finite {w : Spectrum K | ‖x - w.z‖ < x - 1/2} := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (‖(x:ℂ)‖ + (x - 1/2)) (by cash : (1:ℝ)<2)
  refine (spectrum_finite K j).subset ?_
  intro w hw
  have h := norm_sub_le (x:ℂ) (x - w.z)
  rw [sub_sub_cancel] at h
  exact h.trans ((add_le_add le_rfl (le_of_lt hw)).trans hj.le)

private lemma violator (h : ¬ RH K) :
    ∃ (x : ℝ) (i : Spectrum K), 1 < x ∧ ‖x - i.z‖ < x - 1/2 ∧ ∀ w : Spectrum K, ‖x - i.z‖ ≤ ‖x - w.z‖ := by
  obtain ⟨w,right⟩ : ∃ w : Spectrum K, 1/2 < w.z.re := by
    obtain ⟨w,ne⟩ := not_forall.mp h
    rcases lt_or_gt_of_ne ne with l|r
    · exact ⟨reflect K w,by rw [reflect_z,Complex.sub_re,Complex.one_re]; cash⟩
    · exact ⟨w,r⟩
  obtain ⟨x,hx,gap⟩ := find_disk _ right
  obtain ⟨i,hi,min⟩ := Set.exists_min_image _ (fun w : Spectrum K => ‖x - w.z‖) (finite_disk K x) ⟨w,gap⟩
  refine ⟨x,i,hx,hi,fun u => ?_⟩
  rcases lt_or_ge ‖x - u.z‖ (x - 1/2) with inside|outside
  · exact min u inside
  · exact (le_of_lt hi).trans outside

private lemma damp (A B : Band) (x r t : ℝ) :
    echo (fun w : Spectrum K => toll A B w.z) (fun w => x - w.z) r 0 t =
      (↑(kernel K A B 0 t * exp (-(t*(x-1/2)))) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  refine HasSum.tsum_eq (((kernel_sum K A B 0 t).mul_right _).congr_fun (fun w => ?_))
  rw [sample,pow_zero,mul_one,mul_assoc,carrier, ← Complex.exp_add,pulse]
  congr 2
  push_cast
  ring

lemma line_test (A B : Band) (σ C : ℝ)
    (obs : ∀ᶠ t in atTop, |kernel K A B 0 t| ≤ σ * kernel K A B 0 t + C * t)
    (mode : σ = 0 ∨ ∀ w : Spectrum K, w.z.im ≠ 0) :
    RH K := by
  by_contra bad
  obtain ⟨x,i,hx,gap,min⟩ := violator K bad
  let c (w : Spectrum K) := toll A B w.z
  let z (w : Spectrum K) := x - w.z
  have stable (w : Spectrum K) : 0 < (z w).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    cash [w.strip.2]
  let r := ‖z i‖
  have hr : 0 < r := (stable i).trans_le (Complex.re_le_norm _)
  have basis : PoleTest.Basis c z r := ⟨(corners_sum K A B).summable.norm, hr,stable,min⟩

  obtain ⟨b,hb,bl⟩ := exists_between gap
  let δ := x - 1/2 - b
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and obs)
  refine basis.impossible (σ := σ) (M := |C| / δ) (hT T le_rfl).1 hb ?_ ?_
    (i := i) rfl (toll_ne K A B i) ?_ ?_
  · intro t ht
    obtain ⟨tp,le⟩ := hT _ ht
    have bound : C*t ≤ |C| / δ * exp (t*δ) := by
      cash [add_one_le_exp (t*δ), |C| *t]
    unfold c z
    rw [damp, Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),Complex.ofReal_re,
      show -(t*b) = t*δ + -(t*(x-1/2)) by cash,exp_add,
      ← mul_assoc (|C| / δ), ← mul_assoc σ,← add_mul]
    exact mul_le_mul_of_nonneg_right (le.trans (by gcongr)) (exp_pos _).le
  · refine mode.imp_right (fun h w e => h w ?_)
    have := congrArg Complex.im e
    simp [z] at this
    exact this
  · exact (finite_disk K x).subset (fun w (e : z w = z i) =>
      (congrArg (‖·‖) e).trans_lt gap)
  · intro w e
    exact congrArg (toll A B) (sub_right_inj.mp e)

lemma pairs_two {i : ℝ} (hi : 0 < i) : pairs {0,i} = {(0,i)} := by
  ext ⟨x,y⟩
  simp [mem_pairs]
  constructor
  · rintro ⟨hx,hy,lt⟩; constructor <;> cash
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl,Or.inr rfl,hi⟩

variable {K} {D H : ℝ} {A : Band} {m : ℕ}

omit [IsGalois ℚ K] in
lemma Shadow.listen (h : Shadow K D A m H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ∀ c, Hue K c →
      -(B*t) ≤ blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t) := by
  obtain ⟨C,L,hc,hl,test⟩ := h.law (m+1) 1 (by cash) zero_lt_one
  refine ⟨C+|down K A m + H + 1|,by cash,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 10] with t gt high c hue
  have pos : 0 < t := by cash
  have g : Gaps L {t} := by
    constructor
    · simpa
    · intro i hi j hj lt
      simp at hi hj; cash
  let f (i : ℝ) := if i = 0 then (m : ℝ) else 1
  have amount : Amount (m+1) {t} m f :=
    ⟨h.low, ite_eq_left rfl, by simp [f,pos.ne', high_amt high], by simp [f,pos.ne,pos.ne']⟩

  specialize test g (Or.inl (by simp)) amount (fun i => if i = 0 then 1 else c)
    (fun _ _ => by split; exact hue_one K; exact hue)
  simp [energyFee,payPairs,pairs_two pos, f, pos.ne', ideal,ping,exactBand] at test
  cash [h.low]

attribute [local instance] ratGal

lemma rat_frequency_ne (w : Spectrum ℚ) : w.z.im ≠ 0 := by
  intro e
  apply no_real_zero w.z.re
  have z : (w.z.re : ℂ) = w.z := Complex.ext rfl e.symm
  rw [z]
  exact w.root

theorem Shadow.line (h : Shadow K D A m H) : RH ℚ ∧ RH K := by
  obtain ⟨B,hb,obs⟩ := h.listen
  have dg := one_d K
  have rat : RH ℚ := by
    apply line_test ℚ A refBand 1 (2*B) _ (.inr rat_frequency_ne)
    filter_upwards [obs,eventually_ge_atTop 0] with t g tp
    cash [g 0 ⟨by cash,by cash⟩] unfold [blend]
  refine ⟨rat, ?_⟩
  let E := envelope ℚ D
  apply line_test K A refBand 0 (d K * B + (d K+1)*E) _ (.inl rfl)
  filter_upwards [obs,eventually_ge_atTop 1] with t g tp
  set x := kernel ℚ A refBand 0 t
  set y := kernel K A refBand 0 t
  have q : |x| ≤ E := envelope_bound ℚ h.shelf (shelf_ref h.shelf.large) (.inr rat)
  have lo : -(B*t) ≤ y := by simpa [blend] using g 1 (hue_one K)
  have hi : y ≤ d K * B * t + (d K+1)*x := by
    have a : -(B*t) ≤ blend (-(d K)⁻¹) x y := g _ ⟨le_rfl,by cash⟩
    cash unfold [blend]
  cash [(d K+1)*E*t]

end OAI.NumberTheory.RankCircuits.DES
