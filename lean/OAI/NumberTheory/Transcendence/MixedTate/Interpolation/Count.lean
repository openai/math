module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Minor

/-!
# Counting by Fourier analysis

The minor-arc lemma lets us reduce an exact count to
a major-arc calculation. Here we establish the needed
convergence for pinned counts.

The equation is a sum of three free blocks with coefficients
Dᵢ (including the pinned factors). In the regime of interest
the archimedean coefficients normalized by X^h tend to fixed
values aᵢ. Their sum is small; more precisely, after scaling
it up by δ⁻¹ it has a limit σ.

We show
* the limit of the normalized count depends on the original
  coefficients (before inclusion of pins) and on a and σ,
  not otherwise on the pin choices;
* when σ is zero, it's strictly positive.

We won't need a closed form for the archimedean factor.
Instead we use a discrete series and observe that when
σ is zero, each limiting archimedean term is nonnegative
by construction.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

/-! ## Pinned targets -/

def imbalance [Step] (h : ℕ) (D : Row → 𝓞 F) :=
  δ⁻¹ • (∑ i, scaled (D i) (X^h))

structure Target (p : Fam Palette) (h : ℕ) (c : Row → 𝓞 F)
    (D : Fam (Row → 𝓞 F)) (a : Row → Arch F) (σ : Arch F) : Prop
    extends Pins p h c D where
  coeff (i : Row) : ToLimit (scaled (D i) (X^h)) (a i)
  balance : ToLimit (imbalance h D) σ

def scaleCount [Step] (L : ℕ) : ℝ := δ * X^L

theorem scaleCount_pos [Step] (L : ℕ) : 0 < scaleCount L :=
  mul_pos δ_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero _)) _)

def blocks (μ : Fleet F) (b : ℕ) := Law.pi (fun i => block (μ i) b)

def total (D x : Row → 𝓞 F) := ∑ i, D i * x i

def count [Step] (h b : ℕ) (μ : Fleet F) (D : Row → 𝓞 F) :=
  scaleCount (h+b) ^ dim F * (blocks μ b).prob (fun x => total D x = 0)

def spanCount [Step] (L C : ℕ) := C * (width * X^(L-1))

theorem spanCount_eq [Step] {L} (hL : 0 < L) (C : ℕ) :
    (spanCount L C : ℝ) = C * scaleCount L := by
  obtain _|L := L
  · cases hL
  simp [spanCount,scaleCount,width_eq,pow_succ',mul_assoc]

variable {C : ℕ}

theorem spanCount_pos [Step] (hC : 0 < C) (L : ℕ) : 0 < spanCount L C :=
  mul_pos hC (Nat.pos_of_neZero _)

theorem coarse_span (hC : 0 < C) {L : ℕ} (hL : 0 < L) :
    Coarse (spanCount L C) L where
  pos := always (spanCount_pos hC L)
  saving := by
    simp only [spanCount_eq,hL, scaleCount]
    price [smallδ,largeX]

variable {p : Fam Palette} {h b : ℕ} {c : Row → 𝓞 F}
    {D D' : Fam (Row → 𝓞 F)} {μ : Fam (Fleet F)}
    {a : Row → Arch F} {σ : Arch F}

theorem Long.add_pos (hl : Long F h b) : 0 < h+b := by
  have := hl.pos
  omega

section
omit [NumberField F]

theorem row_scaled [Step] (d x : 𝓞 F) (h b : ℕ) :
    scaled (d*x) (scaleCount (h+b)) =
      δ⁻¹ • scaled d (X^h) + scaled d (X^h) * dev x (X^b) := by
  have e : scaled (d*x) (scaleCount (h+b)) =
      δ⁻¹ • scaled (d*x) (X^h * X^b) := by
    rw [scaled,scaled,smul_smul,scaleCount,pow_add,mul_inv]
  rw [e,scaled_mul,dev,mul_smul_comm,← smul_add,mul_sub,mul_one,add_sub_cancel]

theorem total_scaled [Step] (D x : Row → 𝓞 F) (h b : ℕ) :
    scaled (total D x) (scaleCount (h+b)) =
      imbalance h D + ∑ i, scaled (D i) (X^h) * dev (x i) (X^b) := by
  rw [scaled,total,map_sum,smul_sum,imbalance,smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => row_scaled ..

end

variable [IsTotallyComplex F]

theorem Ready.batch (hs : Ready p μ h b) (i : Row) :
    SlotLaw (↑X ^ b) (block (μ i) b) :=
  (hs.slot i).blocks hs.long.pos

theorem Target.bound (hD : Target p h c D a σ) (hs : Ready p μ h b)
    (x : Fam (Row → 𝓞 F)) (hx : Ev (x ∈ (blocks μ b).supp)) :
    ‖coord (total D x)‖ ≪[base] scaleCount (h+b) := by
  have he : ‖scaled (total D x) (scaleCount (h+b))‖ ≪[base] 1 := by
    simp only [total_scaled]
    refine Price.norm_add (.norm_of_tendsto hD.balance)
      (.norm_sum (.sum fun i _ => price_mul_bound
        (hD.balanced i).scaled_bound ((hs.batch i).near _
          (hx.mono fun _ hi => Law.mem_supp_pi.mp hi i)).bound))
  simp only [scaled,norm_smul,norm_inv,Real.norm_eq_abs] at he
  price [he,always (scaleCount_pos (h+b)),comparable_coord (total D x)]

theorem Target.exact_count (hD : Target p h c D a σ) (hs : Ready p μ h b) :
    ∀ᶠ C in atTop,
      Ev ((∑ ξ ∈ mesh F (spanCount (h+b) C), summand D μ b ξ) =
        (C:ℂ)^(dim F) * count h b μ D) := by
  classical
  obtain ⟨R,hR,he⟩ := price_uniform_base
    (p:=fun x => x ∈ (blocks μ b).supp) (g:=fun _ => scaleCount (h+b))
    (f:=fun x => ‖coord (total D x)‖) (hD.bound hs)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)]
    with C hC
  have hm := Nat.cast_pos.mp (hR.trans hC)
  filter_upwards [he] with n he
  simp only [summand,tone]
  rw [mesh_count (spanCount_pos hm _)]
  have hp : (blocks μ b).prob (fun x => (spanCount (h+b) C : 𝓞 F) ∣ total D x)
      = (blocks μ b).prob (fun x => total D x = 0) := by
    apply le_antisymm (Law.prob_mono _ (fun x hx hd => zero_of_dvd_small hd ?_))
      (Law.prob_mono _ fun x _ he => by rw [he]; exact dvd_zero _)
    rw [spanCount_eq hs.long.add_pos]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hC (scaleCount_pos _))
    simpa [abs_of_pos (scaleCount_pos _)] using he x hx
  rw [count,← hp, ← Complex.ofReal_natCast (spanCount ..),spanCount_eq hs.long.add_pos]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow, Complex.ofReal_natCast,mul_pow,mul_assoc]
  rfl

/-! ## Major-arc calculation for a single summand -/

def resFreq (C : ℕ) (v : Vec F) := (C:ℝ)⁻¹ • v

theorem shift_wave [Step] {L : ℕ} (hL : 0 < L) (C : ℕ)
    (r : Freq F) (v : Vec F) (x : 𝓞 F) :
    wave (shift (spanCount L C) r v) x =
      wave r x * phase (frequency (resFreq C v) (scaled x (scaleCount L))) := by
  rw [shift,wave_add_left,wave_wrap',spanCount_eq hL,scaled,resFreq]
  simp only [map_smul,smul_apply,smul_smul,mul_inv_rev]

def pulse [Step] (h b C : ℕ) (μ : Fleet F) (D : Row → 𝓞 F)
    (i : Row) (v : Vec F) (r : Freq F) :=
  kernel (X^b) (block (μ i) b) (pull (D i) r)
    (bend (scaled (D i) (X^h)) (resFreq C v))

theorem tone_shift [Step] (h b C : ℕ) (hl : 0 < h+b)
    (μ : Fleet F) (D : Row → 𝓞 F) (i : Row) (r : Freq F) (v : Vec F) :
    tone D μ b i (shift (spanCount (h+b) C) r v) =
      phase (frequency (resFreq C v) (δ⁻¹ • scaled (D i) (X^h))) *
        pulse h b C μ D i v r := by
  rw [tone,cf,pulse,kernel, ← Law.avg_const_mul]
  refine Law.avg_congr fun x _ => ?_
  rw [wave_pull,shift_wave hl,row_scaled,map_add,phase_add,wave_pull,
    archWave,frequency_bend,mul_left_comm]

theorem summand_shift [Step] (h b C : ℕ) (hl : 0 < h+b)
    (μ : Fleet F) (D : Row → 𝓞 F) (r : Freq F) (v : Vec F) :
    summand D μ b (shift (spanCount (h+b) C) r v) =
      phase (frequency (resFreq C v) (imbalance h D)) * ∏ i, pulse h b C μ D i v r := by
  rw [imbalance,smul_sum,map_sum,phase_sum]
  simp only [summand,tone_shift h b C hl,prod_mul_distrib]

omit [IsTotallyComplex F] in
theorem resFreq_spec (hC : 0 < C) (v : Fam (Vec F)) :
    ‖resFreq C v‖ ≍[base] ‖v‖ := by
  simp only [resFreq,norm_smul,norm_inv,Real.norm_eq_abs]
  price [Nat.cast_pos (α:=ℝ) |>.mpr hC]

theorem Pins.adjust (hD : Pins p h c D) (hC : 0 < C)
    (v : Fam (Vec F)) (i : Row) :
    ‖bend (scaled (D i) (X^h)) (resFreq C v)‖ ≍[base] ‖v‖ :=
  ((hD.balanced i).bend _).trans (resFreq_spec hC v)

/-- The archimedean part. -/
def archTerm [Step] (h b C : ℕ) (μ : Fleet F) (D : Row → 𝓞 F) (v : Vec F) :=
  phase (frequency (resFreq C v) (imbalance h D)) * ∏ i, pulse h b C μ D i v 0

variable {v : Fam (Vec F)}

/-- At major frequencies, separate a Ramanujan factor. -/
theorem Pins.major (hD : Pins p h c D) (hs : Ready p μ h b) (hC : 0 < C)
    (hv : ‖v‖ ≪[modest] 1) {r : Fam (Freq F)} (hr : Low r) :
    Close modest 1
      (summand D μ b (shift (spanCount (h+b) C) r v))
      (contact c r * archTerm h b C μ D v) := by
  have hl := hs.long.add_pos
  have hp (i : Row) : Close modest 1
      (pulse h b C μ D i v r)
      (Interpolation.ram (pull (c i) r) * pulse h b C μ D i v 0) := by
    simp only [pulse,map_zero]
    refine ((hs.batch i).separate _ _ (hr.pull_low (D i))
      ((hD.adjust hC v i).1.of_base.trans hv)).congr_right ?_
    filter_upwards [hD.ram hr i] with n hn; rw [hn]
  have ht := Close.prod_one (t:=univ) (fun i _ => hp i)
    (fun i _ => Price.of_norm_le (always (kernel_norm ..)))
  simp only [prod_mul_distrib] at ht
  simp only [summand_shift,hl]
  refine (ht.by_mul (by simp; exact .refl _)).congr_right ?_
  filter_upwards [hr.pos] with n hn
  rw [contact_eq c hn,archTerm,mul_left_comm]

theorem Pins.arch_decay (hD : Pins p h c D) (hs : Ready p μ h b) (hC : 0 < C)
    (hv : ‖v‖ ≪[modest] 1) :
    ‖archTerm h b C μ D v‖ ≪[base] ((1+‖floorVec v‖) ^ smooth F)⁻¹ := by
  calc
    _ ≪[base] ‖pulse h b C μ D 0 v 0‖ := by
      refine Price.of_norm_le (always ?_)
      intro
      rw [archTerm,norm_mul,norm_phase,one_mul,norm_prod, ← mul_prod_erase _ _ (mem_univ 0)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => kernel_norm ..))
    _ ≪[base] decay v := by
      simp only [pulse,map_zero]
      have ha := hD.adjust hC v 0
      exact ((hs.batch 0).decays _ (ha.1.of_base.trans hv)).trans (decay_comparable ha).1
    _ ≍[base] _ := ((comparable_floor v).symm.pow _).inv

/-- Candidate dominator indexed by rational and integer offset. -/
def dom (c : Row → 𝓞 F) (z : Freq F × Lat F) : ℝ :=
  ‖contact c z.1‖ * ((1+‖z.2‖) ^ smooth F)⁻¹

theorem Pins.domination (hD : Pins p h c D) (hs : Ready p μ h b) (hC : 0 < C)
    {s : Fam (Finset (Freq F))} (hsub : Ev (s ⊆ mesh F (spanCount (h+b) C)))
    (hsig : 1 ≪[modest] ∑ ξ ∈ s, ‖summand D μ b ξ‖) :
    ∃ ξ : Fam (Freq F), Ev (ξ ∈ s) ∧
      ‖summand D μ b ξ‖ ≪[base] dom c (meshCode (spanCount (h+b) C) X ξ) := by
  obtain ⟨ξ,hξ,hhi,hr,hv⟩ :=
    hs.key hD (coarse_span hC hs.long.add_pos) hsub hsig
  have he := hD.major hs hC hv hr
  simp only [shift_offset,spanCount_pos,hC] at he
  refine ⟨ξ,hξ,(he.norm.symm.comparable hhi).2.trans ?_⟩
  simp only [dom,meshCode,norm_mul]
  exact Price.mul (.refl _) (hD.arch_decay hs hC hv)

/-! ## The limit -/

/-- Fixed archimedean limiting term at real frequency v. -/
def responseTerm (hs : Ready p μ h b) (C : ℕ) (a : Row → Arch F)
    (σ : Arch F) (v : Vec F) : ℂ :=
  phase (frequency (resFreq C v) σ) *
    ∏ i, Complex.ofReal ((hs.batch i).response (bend (a i) (resFreq C v)))

theorem Target.arch_limit (hD : Target p h c D a σ) (hs : Ready p μ h b)
    (C : ℕ) (v : Vec F) :
    ToLimit (archTerm h b C μ D v) (responseTerm hs C a σ v) := by
  simp only [archTerm,pulse,responseTerm,map_zero,ToLimit]
  refine Tendsto.mul ((continuous_phase.comp
    (frequency (resFreq C v)).continuous).tendsto σ |>.comp hD.balance)
    (tendsto_finsetProd _ fun i _ => ?_)
  exact (hs.batch i).response_limit' (close_bend (Close.of_limits (hD.coeff i) tendsto_const_nhds) _)

@[simp] theorem responseTerm_zero (hs : Ready p μ h b) (C : ℕ) (a : Row → Arch F) (σ : Arch F) :
    responseTerm hs C a σ 0 = 1 := by
  have e (x : Arch F) : bend x 0 = 0 := by simp [bend]
  simp [responseTerm,resFreq,e]

open scoped ComplexOrder in
theorem responseTerm_nn (hs : Ready p μ h b) (C : ℕ) (a : Row → Arch F) (v : Vec F) :
    0 ≤ responseTerm hs C a 0 v := by
  simp only [responseTerm,map_zero,phase_zero,one_mul]
  exact prod_nonneg (fun i _ => by simpa using ((hs.batch i).response_nonneg (bend (a i) (resFreq C v))))

def limitTerm (hs : Ready p μ h b) (C : ℕ) (c : Row → 𝓞 F) (a : Row → Arch F) (σ : Arch F)
    (z : Freq F × Lat F) : ℂ :=
  contact c z.1 * responseTerm hs C a σ (realVec z.2)

theorem Target.series (hD : Target p h c D a σ) (hs : Ready p μ h b) (hC : 0 < C) :
    Summable (limitTerm hs C c a σ) ∧
      ToLimit (∑ ξ ∈ mesh F (spanCount (h+b) C), summand D μ b ξ)
        (∑' z, limitTerm hs C c a σ z) := by
  let m : Fam ℕ := spanCount (h+b) C
  have hd (k : ℕ) (hk : 0 < k) : Ev (k ∣ m) :=
    (divides_width hk).mono fun _ hi => dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hi _) _
  have hm : ↑X^2 ≪≪[base] ↑m := by
    have he : Ev ((m:ℝ) = C * scaleCount (h+b)) := always (spanCount_eq hs.long.add_pos C)
    simp only [scaleCount] at he
    price [he,hs.long.room',modestδ,(show (0:ℝ) < C by positivity)]
  obtain ⟨_,_,hsg⟩ := singular_series hD.admissible
  have hdom : Summable (dom c) := by
    unfold dom
    have pre := hsg.summable.norm.mul_of_nonneg (decay_summable (F:=F)) (fun _ => norm_nonneg _)
      (fun _ => by change 0 ≤ _; positivity)
    exact pre
  refine coded_convergence (mesh F m) (summand D μ b) (meshCode m X)
    (always (by intro; exact meshCode_inj (spanCount_pos hC _) _))
    _ ?_ (dom c) (fun _ => by unfold dom; positivity)
    hdom
    (fun _ => hD.toPins.domination hs hC)
  rintro ⟨r,n⟩
  by_cases hr : 0 < addOrderOf r
  · exact Or.inl ⟨_,meshCode_fixed hd largeX hm r hr n,
      (hD.toPins.major hs hC (.const _) (.const hr)).limit
        (tendsto_const_nhds.mul (hD.arch_limit hs C (realVec n)))⟩
  · refine Or.inr ⟨always (fun ξ _ e => ?_), ?_⟩
    · have er : nearest X ξ = r := congrArg Prod.fst e
      exact hr (er ▸ (mem_rationals.mp (nearest_mem (Nat.pos_of_neZero X) ξ)).1)
    · simp [limitTerm,contact,hr]

open scoped ComplexOrder in
theorem Target.series_pos (hD : Target p h c D a 0) (hs : Ready p μ h b) (hC : 0 < C) :
    0 < ∑' z, limitTerm hs C c a 0 z := by
  obtain ⟨d,hd,hd'⟩ := singular_series hD.admissible
  have ht := (hD.series hs hC).1
  have ha : Summable (fun n : Lat F => responseTerm hs C a 0 (realVec n)) := by
    simpa [limitTerm] using ht.prod_factor 0
  rw [ht.tsum_prod]
  simp only [limitTerm,tsum_mul_left]
  rw [tsum_mul_right,hd'.tsum_eq]
  exact mul_pos (by simpa) (ha.tsum_pos (fun _ => responseTerm_nn ..) 0 (by simp))

theorem Target.to_series (hD : Target p h c D a σ) (hs : Ready p μ h b) :
    ∀ᶠ C in (atTop : Filter ℕ), ToLimit (count h b μ D)
      ((∑' z, limitTerm hs C c a σ z).re / (C:ℝ)^dim F) := by
  filter_upwards [hD.exact_count hs,eventually_gt_atTop 0] with C he hC
  refine ((Complex.continuous_re.continuousAt.tendsto.comp (hD.series hs hC).2).div_const
    ((C:ℝ)^dim F)).congr' ?_
  filter_upwards [he] with n hn
  simp only [Function.comp_apply,hn]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,Complex.ofReal_re]
  field_simp

/-- Strictly positive limiting normalized count for centered targets. -/
theorem Target.positive (hD : Target p h c D a 0) (hs : Ready p μ h b) :
    ∃ d : ℝ, 0 < d ∧ ToLimit (count h b μ D) d := by
  obtain ⟨C,ht,hC⟩ := ((hD.to_series hs).and (eventually_gt_atTop 0)).exists
  exact ⟨_,div_pos (Complex.pos_iff.mp (hD.series_pos hs hC)).1 (by positivity), ht⟩

/-- Two pinnings with the same target give asymptotically equal
normalized counts (vanishing difference). -/
theorem Target.difference (hD : Target p h c D a σ)
    (hD' : Target p h c D' a σ) (hs : Ready p μ h b) :
    ToLimit (count h b μ D - count h b μ D') 0 := by
  obtain ⟨_,ht,ht'⟩ := ((hD.to_series hs).and (hD'.to_series hs)).exists
  simpa only [sub_self] using ht.sub ht'

/-! ## Appending common extra pins -/

variable {Y : Fam (Row → 𝓞 F)} {d : ℕ}

section
omit [IsTotallyComplex F]

omit [NumberField F] in
theorem imbalance_mul [Step] (h d : ℕ) (D Y : Row → 𝓞 F) :
    imbalance (h+d) (D*Y) =
      imbalance h D + ∑ i, scaled (D i) (X^h) * dev (Y i) (X^d) := by
  rw [← total_scaled,imbalance,scaled,total,map_sum,smul_sum,smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [scaled,smul_smul,scaleCount,mul_inv]; rfl

theorem Target.extend (hD : Target p h c D a σ)
    (hY : ∀ i : Row, Ev (Allowed p i (Y i)))
    {v : Row → Arch F} (hv : ∀ i : Row, ToLimit (dev (Y i) (X^d)) (v i)) :
    Target p (h+d) c (D*Y) a (σ + ∑ i, a i * v i) := by
  have hn (i : Row) : Near (Y i) (X^d) := Price.norm_of_tendsto (hv i)
  refine ⟨⟨hD.admissible,fun i => ?_, fun i => ?_⟩,fun i => ?_,?_⟩
  · obtain ⟨x,hx⟩ := hD.origin i
    exact ⟨x * Y i,(hx.and (hY i)).mono fun _ hi =>
      ⟨hi.1.1.mul hi.2, by rw [Pi.mul_apply,hi.1.2,mul_assoc]⟩⟩
  · simp only [pow_add]
    exact (hD.balanced i).mul (hn i).balanced
  · simp only [Pi.mul_apply,pow_add,scaled_mul]
    simpa only [mul_one] using (hD.coeff i).mul (hn i).limit
  · simp only [imbalance_mul]
    exact hD.balance.add (tendsto_finsetSum _ (fun i _ => (hD.coeff i).mul (hv i)))

end

theorem Target.extra (hD : Target p h c D a σ)
    (hD' : Target p h c D' a σ) (hs : Ready p μ (h+d) b)
    (hY : ∀ i : Row, Ev (Allowed p i (Y i)))
    (hn : ∀ i : Row, Near (Y i) (X^d)) :
    ToLimit (count (h+d) b μ (D*Y) - count (h+d) b μ (D'*Y)) 0 := by
  choose v hv using fun i => (hn i).bound.exists_tendsto_of_norm
  exact (hD.extend hY hv).difference (hD'.extend hY hv) hs


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
