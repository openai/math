module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Slots
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Sieve

/-!
# Generating laws for slots

The sieve and coloring estimates let us turn any center law satisfying
`Thick` at scale X into an allowed law. We first jitter and then tilt
by the color weights; we'll control the major kernel of the result in
terms of that of the center.

In particular:

* Use a spline (center formed using sums and differences of samples
  from boxes) for setup of slot laws.
* Use small boxes as centers to get allowed elements near more
  general prescribed locations.

We arrange that for any prime the probability it divides the norm is
small; in particular, the conclusions are robust to later blocking
out a small number of primes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

/-! ## Additive convolution -/

section
variable {A E : Type*} [AddCommGroup A] [AddCommMonoid E] [Module ℝ E]

def smoothBy (μ ν : Law A) :=
  μ.bind (fun x => ν.map (· + x))

theorem avg_smooth (μ ν : Law A) (f : A → E) :
    (smoothBy μ ν).avg f = μ.avg (fun x => ν.avg (fun y => f (y+x))) := by
  simp [smoothBy]

theorem mem_smooth {μ ν : Law A} {x} :
    x ∈ (smoothBy μ ν).supp ↔ ∃ a ∈ μ.supp, ∃ b ∈ ν.supp, b+a=x := by
  simp [smoothBy]

theorem smooth_comm (μ ν : Law A) : smoothBy μ ν = smoothBy ν μ := by
  refine Law.ext_avg fun f => ?_
  rw [avg_smooth,avg_smooth,Law.avg_comm]
  exact Law.avg_congr fun _ _ => Law.avg_congr fun _ _ => by rw [add_comm]

theorem weight_smooth (μ ν : Law A) (x : A) :
    (smoothBy μ ν).weight x = ν.avg (fun y => μ.weight (x-y)) := by
  rw [smooth_comm, smoothBy, Law.weight_bind]
  exact Law.avg_congr fun _ _ => by
    rw [Law.weight_map,← Law.prob_eq_weight]
    simp only [eq_sub_iff_add_eq]

end

open scoped ComplexConjugate

theorem cf_smooth (μ ν : Law (𝓞 F)) (ξ : Freq F) :
    cf (smoothBy μ ν) ξ = cf μ ξ * cf ν ξ := by
  simp only [cf,avg_smooth,wave_add,Law.avg_mul_const,Law.avg_const_mul]
  rw [mul_comm]

theorem cf_neg (μ : Law (𝓞 F)) (ξ : Freq F) :
    cf (μ.map (-·)) ξ = conj (cf μ ξ) := by
  simp only [cf,Law.avg_map,wave_neg]
  exact (μ.map_avg_linear Complex.conjAe.toLinearEquiv.toLinearMap _).symm

variable {μ ν : Fam (Law (𝓞 F))} {r : Fam ℝ}

theorem Thick.smooth (h : Thick r μ)
    (hν : ∀ y : Fam (𝓞 F), Ev (y ∈ ν.supp) → ‖coord y‖ ≪[base] r) :
    Thick r (smoothBy μ ν) where
  size x hx := by
    obtain ⟨a,ha⟩ := ev_exists.mp (hx.mono fun _ => mem_smooth.mp)
    obtain ⟨b,hb⟩ := ev_exists.mp (ev_and.mp ha).2
    exact ((hν _ (ev_and.mp hb).1).norm_add (h.size a (ev_and.mp ha).1)).congr_left
      (hb.mono fun _ hi => by rw [← map_add,hi.2])
  atom x := by
    simp only [weight_smooth]
    exact price_avg fun _ _ => h.atom _

theorem Thick.rescale (h : Thick r μ) {s : Fam ℝ} (hu : r ≪[base] s)
    (hl : s ≪[modest] r) : Thick s μ where
  size _ hx := (h.size _ hx).trans hu
  atom x := (h.atom x).trans
    ((show r ≍[modest] s from ⟨hu.of_base,hl⟩).pow _).inv.1

theorem thick_Haar {n : Fam ℕ} (hn : Ev (0 < n)) : Thick ↑n (Haar F n) where
  size _ hx := .of_norm_le (hx.mono fun _ => coord_Haar)
  atom x := .of_le (always (Law.nonneg ..)) (hn.mono fun _ hi => atom_Haar hi x)

def translate (μ : Law (𝓞 F)) (a : 𝓞 F) := smoothBy μ (Law.single a)

omit [NumberField F] in
theorem avg_translate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : Law (𝓞 F)) (a : 𝓞 F) (f : 𝓞 F → E) :
    (translate μ a).avg f = μ.avg (fun x => f (a+x)) := by
  simp [translate,avg_smooth]

omit [NumberField F] in
theorem mem_translate {μ : Law (𝓞 F)} {a x : 𝓞 F} :
    x ∈ (translate μ a).supp ↔ ∃ y ∈ μ.supp, a+y=x := by simp [translate,mem_smooth]

theorem Thick.shift (h : Thick r μ) {a : Fam (𝓞 F)}
    (ha : ‖coord a‖ ≪[base] r) : Thick r (translate μ a) :=
  h.smooth fun y hy => ha.congr_left (hy.mono fun _ hi => by simp at hi; rw [hi])

/-! ## Spline center -/

private def boxFactor (n : ℕ) (x : ℝ) : ℂ :=
  (n:ℂ)⁻¹ * ∑ k ∈ segment n, phase (k*x)

private theorem cf_box {n : ℕ} (hn : 0 < n) (v : Vec F) :
    cf (Haar F n) (wrap v) = ∏ i, boxFactor n (v i) := by
  rw [cf,avg_Haar hn,reps,sum_map]
  simp only [wave_wrap,phase_sum,boxFactor]
  rw [prod_mul_distrib,prod_const,card_univ,prod_univ_sum]
  simp [Complex.real_smul,dim]

private theorem factor_le {n : ℕ} (hn : 0 < n) (x) : ‖boxFactor n x‖ ≤ 1 := by
  rw [boxFactor,norm_mul,norm_inv,Complex.norm_natCast]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  exact (norm_sum_le ..).trans (by simp)

private theorem phase_series (n : ℕ) (x : ℝ) :
    ∑ k ∈ segment n, phase (k*x) = ∑ i ∈ range n, (phase x)^i := by
  have h (i : ℕ) : phase (i*x) = (phase x)^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]
  symm
  refine sum_nbij' Nat.cast Int.toNat ?_ ?_ ?_ ?_ ?_
  all_goals simp [segment,h] <;> intros <;> omega

private theorem factor_decay {n : ℕ} (hn : 0 < n) {x} (hx : |x| ≤ 1/2) :
    ‖boxFactor n x‖ * (n*|x|) ≤ 1 := by
  rw [boxFactor,phase_series,norm_mul,norm_inv,Complex.norm_natCast,
    mul_mul_mul_comm,inv_mul_cancel₀ (by positivity),one_mul]
  have h := norm_sub_le ((phase x)^n) 1
  rw [norm_pow,norm_phase,one_pow,norm_one,← geom_sum_mul,norm_mul] at h
  linarith [le_trans (mul_le_mul_of_nonneg_left (phase_lower hx) (norm_nonneg _)) h]

theorem box_decay {n : ℕ} (hn : 0 < n) {v : Vec F} (hv : ‖v‖ ≤ 1/2) :
    ‖cf (Haar F n) (wrap v)‖ * (1 + n * ‖v‖) ≤ 2 := by
  classical
  rw [mul_add,mul_one]
  apply (add_le_add (norm_cf ..) (d:=1) _).trans (by norm_num)
  obtain ⟨i,-,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  have he : ‖v‖ = |v i| := le_antisymm
    ((pi_norm_le_iff_of_nonempty v).mpr fun j => hi j (mem_univ _)) (norm_le_pi_norm v i)
  rw [he] at hv ⊢
  rw [cf_box hn,norm_prod, ← prod_erase_mul _ _ (mem_univ i),mul_assoc]
  calc
    _ ≤ 1 * (_ * _) := mul_le_mul_of_nonneg_right
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => factor_le hn _)) (by positivity)
    _ ≤ 1 := by rw [one_mul]; exact factor_decay hn hv

/-- Sum k+1 independent samples. -/
def repeatLaw (μ : Law (𝓞 F)) : ℕ → Law (𝓞 F)
  | 0 => μ
  | k+1 => smoothBy (repeatLaw μ k) μ

theorem Thick.rep (h : Thick r μ) (k : ℕ) : Thick r (repeatLaw μ k) := by
  induction k with
  | zero => simpa [repeatLaw]
  | succ k ih => simp only [repeatLaw]; exact ih.smooth h.size

def mirrored (μ : Law (𝓞 F)) := smoothBy μ (μ.map (-·))

theorem Thick.mirror (h : Thick r μ) : Thick r (mirrored μ) := by
  refine h.smooth fun y hy => ?_
  obtain ⟨x,hx⟩ := ev_exists.mp (hy.mono fun _ => Law.mem_supp_map.mp)
  exact (h.size _ (ev_and.mp hx).1).congr_left
    (hx.mono fun _ hi => by rw [← hi.2,map_neg,norm_neg])

theorem cf_repeat (μ : Law (𝓞 F)) (k : ℕ) (ξ : Freq F) :
    cf (repeatLaw μ k) ξ = cf μ ξ ^ (k+1) := by
  induction k with
  | zero => simp [repeatLaw]
  | succ k ih => rw [repeatLaw,cf_smooth,ih,pow_succ _ (_+1)]

theorem cf_mirror (μ : Law (𝓞 F)) (ξ : Freq F) :
    cf (mirrored μ) ξ = (‖cf μ ξ‖ ^ 2 : ℝ) := by
  rw [mirrored,cf_smooth,cf_neg,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]

def bell (F : Type) [Field F] [NumberField F] : Fam (Law (𝓞 F)) :=
  mirrored (repeatLaw (Haar F width) (dim F))

def spline (F : Type) [Field F] [NumberField F] : Fam (Law (𝓞 F)) :=
  translate (bell F) X

theorem thick_bell : Thick ↑width (bell F) :=
  ((thick_Haar (always (Nat.pos_of_neZero _))).rep _).mirror

theorem thick_spline : Thick ↑X (spline F) := by
  have h : ↑width ≪[base] ↑X := by price [δ_specs,always width_eq]
  refine (thick_bell.rescale h modest_width.2).shift ?_
  have he : Ev (‖coord (X : 𝓞 F)‖ ≤ X * ‖coord (1:𝓞 F)‖) :=
    always (by intro; rw [← nsmul_one X,map_nsmul]; exact norm_nsmul_le ..)
  exact Price.trans (.of_norm_le he) (by price)

omit [NumberField F] in
theorem dev_shift_X [Step] (x : 𝓞 F) :
    dev ((X:𝓞 F)+x) X = scaled x width := by
  have h : (X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [dev,scaled,map_add,map_natCast,smul_add,scaled,
    ← (show X • (1:Arch F) = _ from nsmul_one X), ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h,
    add_sub_cancel_left,smul_smul,width_eq,mul_inv]

variable [IsTotallyComplex F]

theorem near_spline (x : Fam (𝓞 F)) (hx : Ev (x ∈ (spline F).supp)) : Near x ↑X := by
  obtain ⟨y,hy⟩ := ev_exists.mp (hx.mono fun _ => mem_translate.mp)
  have he : Ev (‖dev x X‖ = |(width:ℝ)⁻¹| * ‖im y‖) :=
    hy.mono fun _ hi => by rw [← hi.2,dev_shift_X,scaled,norm_smul,Real.norm_eq_abs]
  unfold Near
  price [he,thick_bell.size _ (ev_and.mp hy).1,comparable_coord y]

theorem kernel_spline [Step] (f : Vec F) :
    kernel X (spline F) 0 f =
      ((‖cf (Haar F width) (wrap ((width:ℝ)⁻¹ • f))‖ ^ smooth F)^2 : ℝ) := by
  rw [kernel_arch,spline,avg_translate]
  have e (x : 𝓞 F) : archWave X f ((X:𝓞 F)+x) = wave (wrap ((width:ℝ)⁻¹ • f)) x := by
    rw [archWave,dev_shift_X,scaled,map_smul,wave_wrap',map_smul,smul_apply]
  rw [funext e,← cf,bell,cf_mirror,cf_repeat,norm_pow,smooth]

theorem soft_spline : Soft ↑X (spline F) where
  positive f := by
    let g : Fam ℝ := (‖cf (Haar F width) (wrap ((width:ℝ)⁻¹ • f))‖ ^ smooth F)^2
    have hg : g ≪[base] 1 :=
      ((Price.of_norm_le (always (norm_cf ..))).pow_bound _).pow_bound _
    obtain ⟨a,hl⟩ := hg.exists_tendsto
    exact ⟨a,ge_of_tendsto hl (always (sq_nonneg _)),
      by simp only [kernel_spline]; exact hl.ofReal⟩
  decays f hf := by
    let v : Fam (Vec F) := (width:ℝ)⁻¹ • f
    let g : Fam ℝ := ‖cf (Haar F width) (wrap v)‖
    have hw : 1 ≪≪[modest] ↑width := hugeX.trans_price modest_width.2
    have he : Ev (width*‖v‖ = ‖f‖) := always (by
      intro
      have := Nat.pos_of_neZero width
      rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        mul_inv_cancel_left₀ (by positivity)])
    have hv : Ev (‖v‖ ≤ 1/2) := by price [he,hf,hw]
    have hg₁ : g ≪[base] 1 := .of_norm_le (always (norm_cf ..))
    have hg₂ : Ev (g * (1 + ‖f‖) ≤ 2) := by
      filter_upwards [he,hv] with i he hv
      rw [← he]
      exact box_decay (Nat.pos_of_neZero _) hv
    have hg : g ≪[base] (1+‖f‖)⁻¹ := by price [hg₂,always (norm_nonneg f),always (show 0 ≤ g from norm_nonneg _)]
    have hg' : g ^ smooth F ≪[base] decay f := by simpa [decay] using hg.pow (smooth F)
    simp only [kernel_spline,Complex.norm_of_nonneg (sq_nonneg _)]
    change (g ^ smooth F)^2 ≪[base] decay f
    price [hg',hg₁.pow_bound (smooth F)]

/-! ## Wide range of targets -/

omit [IsTotallyComplex F] [NumberField F] in
theorem scaled_add (x y : 𝓞 F) (r : ℝ) :
    scaled (x+y) r = scaled x r + scaled y r := by simp [scaled,smul_add]

/-- A target can be rounded accurately and then fattened by a small box. -/
theorem center_any (t : Fam (Arch F)) (ht : ‖t‖ ≪[base] 1) :
    ∃ μ : Fam (Law (𝓞 F)), Thick ↑X μ ∧
      ∀ a : Fam (𝓞 F), Ev (a ∈ μ.supp) → Close base δ (scaled a ↑X) t := by
  let u : Fam (Arch F) := (X:ℝ) • t
  let a : Fam (𝓞 F) := coord.symm (floorVec (vectors u))
  have he : ‖u-im a‖ ≪[base] 1 :=
    (comparable_map vectors (u-im a)).2.trans
      (.of_norm_le (always (by intro; simpa [a] using (floor_error (vectors u)).le)))
  have hu : ‖u‖ ≪[base] ↑X := by
    simp only [u,norm_smul,Real.norm_eq_abs]
    price [ht]
  have ha : ‖coord a‖ ≪[base] ↑X := by
    apply (comparable_coord a).1.trans
    have h : ‖-(u-im a)‖ ≪[base] ↑X :=
      (by simpa only [norm_neg] using he.trans hugeX.base.price)
    simpa using hu.norm_add h
  have hk := thick_Haar (F:=F) (always (Nat.pos_of_neZero coreSize))
  have hc : ↑coreSize ≪[base] ↑X := by price [always coreSize_eq,smallδ]
  refine ⟨_,(hk.rescale hc modest_coreSize.2).shift ha,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := ev_exists.mp (hx.mono fun _ => mem_translate.mp)
  have hdiff : ‖im x-u‖ ≪[base] ↑coreSize := by
    have hc' : 1 ≪[base] ↑coreSize := by price [hugeX,modest_coreSize]
    have h₁ : ‖im a-u‖ ≪[base] ↑coreSize :=
      (he.trans hc').congr_left (always (norm_sub_rev ..))
    have h₂ := (comparable_coord y).2.trans (hk.size y (ev_and.mp hy).1)
    exact (h₁.norm_add h₂).congr_left
      (hy.mono fun _ hi => by rw [← hi.2,map_add,sub_add_eq_add_sub])
  have e : Ev (‖scaled x ↑X - t‖ = |(X:ℝ)⁻¹| * ‖im x-u‖) := always (by
    intro
    rw [← Real.norm_eq_abs, ← norm_smul, scaled, smul_sub]
    dsimp only [u]
    rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne _))])
  unfold Close
  price [e,hdiff,always coreSize_eq,δ_specs]

/-! ## Major kernel after jitter and reweighting -/

variable {p : Fam Palette}

omit [IsTotallyComplex F] in
theorem Thick.in_box (h : Thick ↑X μ) : Ev (μ.supp ⊆ workspace F) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => in_workspace (h.size _ hx)

omit [IsTotallyComplex F] in
theorem Thick.avg_bound (h : Thick ↑X μ) (f : Fam (𝓞 F → ℝ)) :
    μ.avg f ≪[modest] (∑ a ∈ workspace F, |f a|) * ((X:ℝ)^dim F)⁻¹ := by
  have e : Ev (μ.avg f = ∑ a ∈ workspace F, μ.weight a * f a) :=
    h.in_box.mono fun _ => μ.avg_eq_sum f
  refine Price.trans (.of_eq e) ?_
  simp only [mul_comm _ (_⁻¹),mul_sum]
  exact Price.sum_variable (fun a _ => (h.atom a).mul (comparable_abs _).2)
    (always (by intro _ _ _; positivity))

omit [IsTotallyComplex F] in
theorem Fair.for_center (hp : Fair F p) (h : Thick ↑X μ)
    {ξ : Fam (Freq F)} (hξ : Low ξ) (i : Fam Row) (g : Fam (𝓞 F → ℂ))
    (hg : Ev (∀ a, ‖g a‖ ≤ 1)) :
    ‖μ.avg (fun a => discrepancy a ξ i p * g a)‖ ≪≪[modest] 1 := by
  have he : Ev (‖μ.avg (fun a => discrepancy a ξ i p * g a)‖ ^ 2 ≤
      μ.avg (fun a => ‖discrepancy a ξ i p‖ ^ 2)) := by
    filter_upwards [hg] with j hj
    refine (Law.sq_norm_avg_le ..).trans (Law.avg_mono _ fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hj a)
  have hh := h.avg_bound (fun a => ‖discrepancy a ξ i p‖ ^ 2)
  simp only [abs_pow,abs_norm] at hh
  price [he,hh,hp ξ hξ i]

theorem jitter_scaled {a x : Fam (𝓞 F)} (hx : Ev (x ∈ (jitter a).supp)) :
    Close modest δ (scaled x ↑X) (scaled a ↑X) := by
  have h := (comparable_coord (x-a)).2.of_base.trans_saving (jitter_small hx)
  simp only [Close,scaled,← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs]
  price [h,δ_specs]

theorem jitter_arch {a x : Fam (𝓞 F)} (hx : Ev (x ∈ (jitter a).supp))
    {f : Fam (Vec F)} (hf : ‖f‖ ≪[modest] 1) :
    Close modest 1 (archWave ↑X f x) (archWave ↑X f a) := by
  refine Close.phase (Close.real ?_)
  simp only [← map_sub]
  refine (price_frequency _ _).of_base.trans_saving (hf.mul_saving_bound ?_)
  simp only [dev,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  price [(jitter_scaled hx).saving]

theorem Fair.raw (hp : Fair F p) (h : Thick ↑X μ) (i : Fam Row)
    {ξ : Fam (Freq F)} (hξ : Low ξ) {f : Fam (Vec F)} (hf : ‖f‖ ≪[modest] 1) :
    Close modest 1
      ((μ.bind jitter).avg (fun x => hue p i x * (wave ξ x * archWave ↑X f x)))
      (sifted F * (ram ξ * kernel ↑X μ 0 f)) := by
  let g : Fam (𝓞 F → ℂ) := archWave ↑X f
  have hg : Ev (∀ a, ‖g a‖ ≤ 1) := always fun _ => (norm_archWave ..).le
  refine Close.trans
    (v := μ.avg (fun a => (jitter a).avg (fun x => hue p i x * wave ξ x) * g a)) ?_ ?_
  · simp only [Law.avg_bind, ← mul_assoc, ← Law.avg_mul_const]
    refine Close.avg fun a ha => Close.avg fun x hx => (jitter_arch hx hf).by_mul ?_
    simp only [norm_mul,norm_wave,mul_one,Complex.norm_real]
    exact (jitter_hue p i ((h.in_box.and ha).mono fun _ hi => hi.1 hi.2) hx).abs
  refine Close.trans
    (v := μ.avg (fun a => (jitter a).avg (fun x => green drum x * wave ξ x) * g a)) ?_ ?_
  · simpa only [Close,discrepancy, ← Law.avg_sub, ← sub_mul]
      using hp.for_center h hξ i g hg
  · simp only [kernel_arch,← mul_assoc, ← Law.avg_const_mul]
    exact Close.avg fun a _ => Close.mul_by (jitter_sieve a hξ)
      (.of_norm_le (hg.mono fun _ hi => hi a))

def SparsePrimes (ν : Fam (Law (𝓞 F))) : Prop :=
  ∀ l : Fam ℕ, ν.prob (fun x => l ∈ sites x) ≪[modest] (↑Z)⁻¹

omit [IsTotallyComplex F] in
theorem sparse_jitter : SparsePrimes (μ.bind jitter) := by
  intro l
  simp only [Law.prob_bind]
  refine Price.trans (.of_le
    (always (Law.avg_nonneg _ fun _ _ => Law.prob_nonneg ..)) ?_)
    ((Price.refl _).const_mul (dim F))
  apply always
  intro
  rw [← div_eq_mul_inv]
  refine μ.avg_le fun a _ => ?_
  by_cases h : ∃ x : 𝓞 F, l ∈ sites x
  · obtain ⟨x,hx⟩ := h
    exact le_trans (Law.prob_mono _ (fun _ _ h => (of_site h).2.2))
      (jitter_bad _ (of_site hx).1 (of_site hx).2.1.le)
  · push Not at h
    have hb : (jitter a).prob (fun x => l ∈ sites x) ≤ 0 :=
      not_lt.mp (fun hv => let ⟨_,_,hx⟩ := (Law.prob_pos ..).mp hv; h _ hx)
    exact hb.trans (by positivity)

theorem prob_price {A : Type*} {μ ν : Fam (Law A)} {C : Cut}
    (h : ∀ a : Fam A, ν.weight a ≪[C] μ.weight a) (p : Fam (A → Prop)) :
    ν.prob p ≪[C] μ.prob p := by
  classical
  simp only [Law.prob_sum]
  refine Price.trans (.sum_variable (fun a _ => h a) (always (fun _ _ => μ.nonneg _))) ?_
  exact .of_le (always (sum_nonneg fun _ _ => μ.nonneg _)) (always (by
    intro
    refine le_trans ?_ (le_of_eq
      (sum_subset (s₂ := (ν.supp.filter p) ∪ (μ.supp.filter p))
        subset_union_right (fun a ha hn => ?_)).symm)
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => μ.nonneg _)
    · by_contra hne
      have hp := (mem_filter.mp ((mem_union.mp ha).resolve_right hn)).2
      exact hn (mem_filter.mpr ⟨Law.mem_supp.mpr hne,hp⟩)))

omit [IsTotallyComplex F] in
theorem Thick.jittered (h : Thick ↑X μ) : Thick ↑X (μ.bind jitter) := by
  refine h.smooth (ν := noise F) (fun y hy => ?_)
  have hx : Ev (y ∈ (jitter (0:𝓞 F)).supp) := hy.mono fun _ hi =>
    Law.mem_supp_map.mpr ⟨y,hi,add_zero _⟩
  simpa using (jitter_small hx).base.price

def Supports (p : Fam Palette) (i : Fam Row) (ν : Fam (Law (𝓞 F))) : Prop :=
  Ev (∀ x ∈ ν.supp, Allowed p i x)

/-- Transfer from a thick center. -/
theorem Fair.transfer (hp : Fair F p) (h : Thick ↑X μ) (i : Fam Row) :
    ∃ ν : Fam (Law (𝓞 F)), Thick ↑X ν ∧ Supports p i ν ∧ SparsePrimes ν ∧
      Ev (ν.supp ⊆ (μ.bind jitter).supp) ∧ MatchKernel ↑X ν μ := by
  let raw : Fam (Law (𝓞 F)) := μ.bind jitter
  let w : Fam (𝓞 F → ℝ) := hue p i
  let m : Fam ℝ := raw.avg w
  have hm : Close modest 1 m (sifted F) := by
    refine Close.uncast ?_
    simpa only [m,Law.ofReal_avg,w,raw,kernel_zero_zero,wave_zero_left,archWave_zero,
      mul_one,ram_zero] using hp.raw h i Low.zero (f:=0) (Price.const _)
  have hm' := hm.comparable sifted_modest.2
  have hm₁ : 1 ≪[modest] m := sifted_modest.2.trans hm'.2.of_base
  have hex : Ev (∃ ν : Law (𝓞 F), ∃ hm : 0 < raw.avg w,
      ν = raw.tilt w (fun _ _ => hue_nonneg ..) hm) := by
    filter_upwards [hm₁.ne (always one_ne_zero)] with j hj
    exact ⟨_,lt_of_le_of_ne (raw.avg_nonneg (fun _ _ => hue_nonneg ..)) hj.symm,rfl⟩
  obtain ⟨ν,hν⟩ := ev_exists.mp hex
  have hs : Ev (∀ x ∈ ν.supp, x ∈ raw.supp ∧ Allowed p i x) := by
    filter_upwards [hν] with j hj x hx
    obtain ⟨_,e⟩ := hj
    rw [e,Law.mem_supp_tilt] at hx
    exact ⟨hx.1,allowed_of_hue hx.2⟩
  have hsub : Ev (ν.supp ⊆ raw.supp) := hs.mono fun _ hi _ hx => (hi _ hx).1
  have hw (x : Fam (𝓞 F)) : ν.weight x ≪[modest] raw.weight x := by
    intro hne
    have hx : Ev (x ∈ raw.supp) := (hsub.and hne).mono fun _ hi =>
      hi.1 (Law.mem_supp.mpr hi.2)
    obtain ⟨a,ha⟩ := ev_exists.mp (hx.mono fun _ => Law.mem_supp_bind.mp)
    have hxw : w x ≪[modest] 1 := jitter_hue _ _
      ((h.in_box.and ha).mono fun _ hi => hi.1 hi.2.1) (ev_and.mp ha).2
    have e : Ev (ν.weight x = raw.weight x * w x / m) := by
      filter_upwards [hν] with j hj
      obtain ⟨_,e⟩ := hj
      rw [e,Law.weight_tilt]
    exact (show ν.weight x ≪[modest] raw.weight x by price [e,hxw,hm₁]) hne
  refine ⟨ν, ⟨fun _ hx => h.jittered.size _ ((hsub.and hx).mono fun _ hi => hi.1 hi.2),
    fun x => (hw x).trans (h.jittered.atom x)⟩, hs.mono (fun _ hi _ hx => (hi _ hx).2),
    (fun l => (prob_price hw _).trans (sparse_jitter l)), hsub, fun ξ f hξ hf => ?_⟩
  refine Close.cancel ((hm.ofReal.symm.mul_by (.of_norm_le (always (kernel_norm ..)))).trans
    ((hp.raw h i hξ hf).congr_left ?_)) ?_
  swap
  · simp only [Complex.norm_real,Real.norm_eq_abs]
    exact price_abs_right.mpr sifted_modest.2
  · filter_upwards [hν] with j hj
    obtain ⟨_,e⟩ := hj
    rw [e,kernel]
    exact (Law.smul_avg_tilt ..).symm

/-! ## Exclusions and output -/

/-- A single raw slot law, before restrictions. -/
theorem Fair.singleSlot (hp : Fair F p) (i : Row) :
    ∃ ν : Fam (Law (𝓞 F)), SlotLaw ↑X ν ∧ Supports p i ν ∧ SparsePrimes ν := by
  obtain ⟨ν,ht,hs,hp,hsub,hk⟩ := hp.transfer thick_spline i
  refine ⟨ν, ⟨ht,soft_spline.matchKernel hk,fun x hx => ?_,
    hs.mono (fun _ hi _ hx => (hi _ hx).rough)⟩,hs,hp⟩
  obtain ⟨a,ha⟩ := ev_exists.mp ((hsub.and hx).mono fun _ hi => Law.mem_supp_bind.mp (hi.1 hi.2))
  have hn := Near.iff.mp (near_spline a (ev_and.mp ha).1)
  have hj := (jitter_scaled (ev_and.mp ha).2).ground.saving.price
  exact Near.iff.mpr ((hj.norm_add hn).congr_left (always (by intro; simp)))

def omitSites (p : Palette) (s : Finset ℕ) : Palette :=
  fun l => if l ∈ s then none else p l

omit [IsTotallyComplex F] in
theorem SparsePrimes.restrict (h : SparsePrimes μ) {i : Fam Row} (hs : Supports p i μ)
    (s : Fam (Finset ℕ)) (ht : ↑(#s) ≪≪[modest] ↑Z) :
    ∃ ν : Fam (Law (𝓞 F)), Refines ν μ ∧ Supports (omitSites p s) i ν := by
  let b : Fam (𝓞 F → Prop) := fun x => ∃ l ∈ s, l ∈ sites x
  have hb : μ.prob b ≪≪[modest] 1 := by
    refine Price.trans_saving (.of_le (always (Law.prob_nonneg ..))
      (always (Law.union_bound _ s (fun l x => l ∈ sites x) (fun _ _ hx => hx))))
      (Price.trans_saving (.sum_card (fun l _ => h l)) ?_)
    price [ht]
  obtain ⟨ν,hν,hb⟩ := Refines.exclude hb
  refine ⟨ν,hν,?_⟩
  filter_upwards [hs,hν.sub,hb] with j hj hsub hb x hx
  have ha := hj x (hsub hx)
  refine ⟨ha.rough,fun l hl => ?_⟩
  have hn : l ∉ s := fun h => hb _ hx ⟨l,h,by simpa [sites,ha.rough]⟩
  exact (ite_eq_right hn).trans (ha.color _ hl)

/-- The palette gives enough freedom across the archimedean range. -/
def Broad (F : Type) [Field F] [NumberField F] (p : Fam Palette) : Prop :=
  ∀ (i : Row) (t : Fam (Arch F)), (‖t‖ ≪[base] 1) →
    ∃ x : Fam (𝓞 F), Ev (Allowed p i x) ∧ Close base δ (scaled x ↑X) t

theorem Fair.broad (hp : Fair F p) (s : Fam (Finset ℕ)) (hs : ↑(#s) ≪≪[modest] ↑Z) :
    Broad F (omitSites p s) := by
  intro i t ht
  obtain ⟨μ,hμ,hc⟩ := center_any t ht
  obtain ⟨ν,-,hsu,hsp,hsub,-⟩ := hp.transfer hμ i
  obtain ⟨ν',hr,hsu'⟩ := hsp.restrict hsu s hs
  obtain ⟨x,hx⟩ := ev_in_supp ν'
  obtain ⟨a,ha⟩ := ev_exists.mp ((hsub.and (hr.mem hx)).mono fun _ hi =>
    Law.mem_supp_bind.mp (hi.1 hi.2))
  exact ⟨x, (hsu'.and hx).mono (fun _ hi => hi.1 _ hi.2),
    (jitter_scaled (ev_and.mp ha).2).ground.trans (hc _ (ev_and.mp ha).1)⟩

abbrev Fleet (F : Type) [Field F] := Row → Law (𝓞 F)

structure Sampler (p : Fam Palette) (μ : Fam (Fleet F)) : Prop where
  slot : ∀ i : Row, SlotLaw ↑X (μ i)
  supports : ∀ i : Row, Supports p i (μ i)
  broad : Broad F p

/-- Generation with robustness: one set of initial laws. Then for
any sufficiently short list of prime exclusions, one can restrict at
negligible cost and obtain a sampler. -/
theorem generate :
    ∃ μ : Fam (Fleet F), (∀ i : Row, SlotLaw ↑X (μ i)) ∧
      ∀ s : Fam (Finset ℕ), (↑(#s) ≪≪[modest] ↑Z) →
        ∃ p : Fam Palette, ∃ ν : Fam (Fleet F),
          Sampler p ν ∧ (∀ i : Row, Refines (ν i) (μ i)) ∧ Ev (∀ l ∈ s, p l = none) := by
  obtain ⟨p,hp⟩ := fair_palette (F:=F)
  choose μ hm using hp.singleSlot
  refine ⟨fun i => μ i, fun i => (hm i).1, fun s hs => ?_⟩
  choose ν hr using fun i => (hm i).2.2.restrict (hm i).2.1 s hs
  exact ⟨_,fun i => ν i,
    ⟨fun i => (hm i).1.refines (hr i).1, fun i => (hr i).2,hp.broad s hs⟩,
    fun i => (hr i).1, always (fun _ hl => ite_eq_left hl)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
