module

public import OAI.NumberTheory.Langlands.SolarAssembly

/-!
# Tilt normalizer overcharge
-/

@[expose] public section

noncomputable section

/-!
## Deck bounds for head surcharge strips
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Analysis.Langlands.Square _root_.MeasureTheory

def strip (w : ℂ → ℝ) (p : Glass) : ℝ := if |p.1| ≤ w p.2 then 1 else 0

lemma strip_nonneg (w p) : 0 ≤ strip w p := by unfold strip; split <;> norm_num

lemma Massing.strip {f : ℂ → ℝ} {a k : ℝ} (hf : Massing slice f a) (hk : 0 ≤ k)
    (mf : Measurable f) (nn : ∀ z, 0 ≤ f z) :
    Massing film (strip (fun z => k * f z)) (2 * k * a) := by
  refine (((hf.scale (-k)).corridor (hf.scale k) (measurable_const.mul mf)
    (measurable_const.mul mf) ?_).eq (by ring)).congr ?_
  · exact fun z => mul_le_mul_of_nonneg_right (by linarith) (nn _)
  · intro p
    simp only [Solar.strip, neg_mul, abs_le]

namespace Blade
variable (b : Blade)

def wideStrip := strip (fun z => (2/b.w) * b.broad z)
def thinStrip := strip (fun z => 56 * b.tight z)

lemma wideStrip_eq {p} (h : b.wall p.1 < b.F p.2 - p.1) : b.wideStrip p = 1 := by
  obtain ⟨hl,hx⟩ := b.wide h
  rw [wideStrip, strip, broad, tail, ite_eq_left hl.le, ite_eq_left hx]

lemma thinStrip_eq {p} (h : b.wall p.1 < b.F p.2 - p.1)
    (h' : b.wall p.1 < b.G p.2 - p.1) : b.thinStrip p = 1 := by
  obtain ⟨hl,hh,hx⟩ := b.narrow h h'
  rw [thinStrip, strip, b.tight_eq hl.le hh, ite_eq_left hx]

lemma wideDeck [BetaAPI] {T d} (ht : 0 < T) (hd : 0 < d) :
    Deck T d b.wideStrip (16 * area / b.a / b.w) := by
  have h : 0 ≤ 2 / b.w := div_nonneg (by norm_num) b.w_pos.le
  refine (((Massing.of_integrable b.integrable_broad).strip h b.broad_meas
    b.broad_nonneg).deck (strip_nonneg _) ht hd).trans ?_
  exact (mul_le_mul_of_nonneg_left b.integral_broad
    (mul_nonneg (by norm_num) h)).trans (le_of_eq (by ring))

lemma thinDeck [BetaAPI] {T d} (ht : 0 < T) (hd : 0 < d) :
    Deck T d b.thinStrip (12544 * area * b.w / b.a) := by
  refine (((Massing.of_integrable b.integrable_tight).strip (by norm_num) b.tight_meas
    b.tight_nonneg).deck (strip_nonneg _) ht hd).trans ?_
  exact (mul_le_mul_of_nonneg_left b.integral_tight (by norm_num)).trans
    (le_of_eq (by ring))

end Blade

namespace Aim
variable {b : Blade} (g : Aim b)

def loss (t : Tilt) (p : Glass) :=
  t.head (g.R * (b.F p.2 - p.1)) - g.shade t p

/-- How much head normalizer we budget for. -/
def toll (b : Blade) (t : Tilt) :=
  t.tax * (16 * area / b.a / b.w) + t.gift * (12544 * area * b.w / b.a)

lemma loss_le {t} (h : Tilt.Safe t) (p : Glass) :
    g.loss t p ≤ g.loss 0 p := by
  have hs : g.shade 0 p - t.tax - t.drop ≤ g.shade t p := h.cover_lo ..
  simp only [loss, Tilt.head, Tilt.tax_zero, Tilt.drop_zero, sub_zero]
  linarith

lemma continuous_loss (t) : Continuous (g.loss t) := by
  unfold loss Tilt.head Blade.F
  fun_prop

lemma deck_loss [BetaAPI] {t T d} (h : Tilt.Safe t) (ht : 0 < T) (hd : 0 < d) :
    Deck T d (fun p => g.loss 0 p - g.loss t p) (toll b t) := by
  refine (((b.wideDeck ht hd).scale h.tax_nn).add ((b.thinDeck ht hd).scale h.gift)).mono
    ((g.continuous_loss 0).sub (g.continuous_loss t)).measurable
    (fun p => sub_nonneg.mpr (g.loss_le h p)) ?_
  intro p
  change (0 : Tilt).loss _ _ _ _ - t.loss _ _ _ _ ≤ _
  refine (h.loss ..).trans ?_
  simp only [mul_lt_mul_iff_right₀ g.R_pos]
  apply add_le_add
  · split
    · rw [b.wideStrip_eq ‹_›, mul_one]
    · exact mul_nonneg h.tax_nn (strip_nonneg ..)
  · split
    · rename_i he
      rw [b.thinStrip_eq he.1 he.2, mul_one]
    · exact mul_nonneg h.gift (strip_nonneg ..)

end Aim

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Scaled detector tariffs; surcharge arithmetic
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Analysis.Langlands.Square

/-- Blade data plus economic parameters. L is the promised archimedean log
bound (unnormalized); M is the total PF denominator, sum of measured weights. -/
structure Offer (b : Blade) where
  L : ℝ
  M : ℝ
  nonneg : 0 ≤ L
  pos : 0 < M

namespace Offer
variable {b : Blade} (o : Offer b)

def tax := b.w^2 / o.M
def gift := 4 * b.margin / o.M
def drop := (o.L + 4 * b.margin) / o.M
def cliff := o.tax + o.drop

def toll := o.tax * (16 * area / b.a / b.w) +
  o.gift * (12544 * area * b.w / b.a)

def tilt (η : ℝ) : Tilt := ⟨o.tax, o.gift, o.drop, η⟩

lemma tax_pos : 0 < o.tax := div_pos (sq_pos_of_pos b.w_pos) o.pos

lemma gift_pos : 0 < o.gift :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le b.margin_ge)) o.pos

lemma drop_pos : 0 < o.drop := by
  have hl := o.nonneg
  have hm := zero_lt_one.trans_le b.margin_ge
  exact div_pos (by positivity) o.pos

lemma cliff_pos : 0 < o.cliff := add_pos o.tax_pos o.drop_pos

lemma safe {η} (h0 : 0 ≤ η) (h1 : η ≤ o.tax) : Tilt.Safe (o.tilt η) :=
  ⟨h0, h1, o.gift_pos.le⟩

lemma tax_M : o.tax * o.M = b.w^2 := div_mul_cancel₀ _ o.pos.ne'
lemma gift_M : o.gift * o.M = 4 * b.margin := div_mul_cancel₀ _ o.pos.ne'
lemma drop_M : o.drop * o.M = o.L + 4 * b.margin := div_mul_cancel₀ _ o.pos.ne'

lemma toll_M :
    o.toll * o.M = (16 + 50176*b.margin) * (area*b.w/b.a) := by
  have hw := b.w_pos
  rw [toll, add_mul, mul_right_comm o.tax, mul_right_comm o.gift, o.tax_M, o.gift_M]
  field_simp
  ring

lemma cliff_M :
    o.cliff * o.M ≤ o.L + 5*b.margin := by
  rw [cliff, add_mul, o.tax_M, o.drop_M]
  linarith [show b.w^2 ≤ 1 from pow_le_one₀ b.w_pos.le (by linarith [b.w_le]),
    b.margin_ge]

/-- The budget fits, with strict slack. -/
lemma fits : o.cliff * b.charge + o.toll < b.fee o.L / o.M := by
  rw [lt_div_iff₀ o.pos, add_mul, o.toll_M, mul_right_comm o.cliff]
  change _ < o.L * b.charge + 60000*b.margin*b.w*area/b.a
  have h1 := mul_le_mul_of_nonneg_right o.cliff_M b.charge_nonneg
  have h2 := mul_le_mul_of_nonneg_left b.charge_le
    (show 0 ≤ 5*b.margin by linarith [b.margin_ge])
  have hp : 0 < (9264*b.margin - 16) * (area*b.w/b.a) :=
    mul_pos (by linarith [b.margin_ge]) (div_pos (mul_pos area_pos b.w_pos) b.a_pos)
  linear_combination h1 + h2 + hp

open _root_.MeasureTheory Filter Topology

/-- Small fixed slack. -/
def slack := (b.fee o.L / o.M - (o.cliff * b.charge + o.toll)) / 4

lemma slack_pos : 0 < o.slack :=
  div_pos (sub_pos.mpr o.fits) (by norm_num)

lemma eventually_total (R : ℝ) :
    ∀ᶠ S in atTop, ∀ g : Aim b, g.R = R → g.S = S →
      g.repair o.cliff + o.toll + 3*o.slack ≤ b.fee o.L / o.M := by
  let k := o.cliff / b.a * (∫ z, b.tight z ∂Bose.slice) + R * 2 * b.charge
  have h : Tendsto (fun S => o.cliff * (b.charge + k/(S-R*2)))
      atTop (𝓝 (o.cliff * (b.charge + 0))) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right
        atTop (-(R*2)) tendsto_id))).const_mul _
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ o.slack_pos))]
    with S hS g rfl rfl
  have : g.repair o.cliff < o.cliff * b.charge + o.slack := hS
  unfold slack at this ⊢
  linear_combination this.le

end Offer

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Normalizer budget under tilt
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose _root_.MeasureTheory

/-- Accumulated clipping normalizer. -/
def normer (d : ℝ) : Mask Space → ℝ
  | .base _ => 0
  | .clip m c => normer d m + ∫ p, maskKernel m c p ∂beta d

namespace Aim
variable {b : Blade} (g : Aim b)

/-- Sum of rebates. -/
def rebate (t : Tilt) : List Arm → Glass → ℝ
  | [], _ => 0
  | i :: l, p => rebate t l p + t.rebate ((g.tip i).read p) (g.wall p)

/-- Total normalizer kernel. -/
def kernel (T : ℝ) (t : Tilt) (l) (p : Space) :=
  (g.start T t).profile p - (g.stack T t l).profile p +
    g.rebate t l (lens T p)

lemma kernel_cons (T t i l p) :
    g.kernel T t (i::l) p =
      g.kernel T t l p + maskKernel (g.stack T t l) (g.add T t i) p := by
  rw [kernel, stack, Mask.profile, rebate, kernel, maskKernel, g.add_profile, g.root_aff,
    ← Tilt.rebate_eq _ (i.bonus t)]
  rw [max_comm]
  linear_combination - min_add_max ((g.stack T t l).profile p)
    (t.clause (i.bonus t) ((g.tip i).read (lens T p)) (g.wall (lens T p)))

lemma massing_normer [BetaAPI] (T) {d t} (hd : 0 < d) (h : Tilt.Safe t) (l) :
    Massing (beta d) (g.kernel T t l) (normer d (g.stack T t l)) := by
  induction l with
  | nil =>
    rw [stack, normer]
    exact Massing.zero.congr (by simp [kernel, stack, Mask.profile, rebate])
  | cons i l ih =>
    rw [stack, normer]
    have hv := g.stack_valid T h (i::l)
    rw [stack] at hv
    exact (ih.add (Massing.of_integrable (BetaAPI.integrable_kernel hd hv))).congr
      (fun p => (g.kernel_cons ..).symm)

lemma kernel_all (T t p) :
    g.kernel T t Arm.all p =
      g.loss t (lens T p) + g.rebate t Arm.all (lens T p) := by
  rw [kernel, start_profile, ← detector, detector_profile, loss, g.read_inlet]

variable [BetaAPI] {T : ℝ}

open Filter Topology

private lemma deck_arm (ht : 0 < T) (i : Arm) :
    ∃ C, ∀ {d t}, 0 < d → Tilt.Safe t →
      Deck T d
        (fun p => (0:Tilt).rebate ((g.tip i).read p) (g.wall p) -
          t.rebate ((g.tip i).read p) (g.wall p)) (t.wear * C) := by
  let f (p : Glass) := (g.tip i).read p
  let r (p : Glass) : ℝ := if f p < g.wall p then 1 else 0
  let C := T * ∫ p, r (lens T p) ∂liquid3
  have hi : Integrable (r ∘ lens T) liquid3 := by
    let s : Set Space := {p | f (lens T p) < g.wall (lens T p)}
    have hf : Continuous f := Pointer.continuous_read _
    have hs : MeasurableSet s := measurableSet_lt (by fun_prop) (by fun_prop)
    have hn : sᶜ ∈ 𝓝 (0 : Space) := by
      have hl : lens T 0 = 0 := Prod.ext (by simp) (by simp)
      have he : (g.wall ∘ lens T) 0 < (f ∘ lens T) 0 := by
        simp only [Function.comp_apply, hl, f, Pointer.read_zero, g.wall_zero]
        exact g.tip_fee i
      filter_upwards [(g.continuous_wall.comp (continuous_lens T)).continuousAt.eventually_lt
        (hf.comp (continuous_lens T)).continuousAt he] with p hp
      exact hp.not_gt
    have hm := BetaAPI.finite hn
    rw [compl_compl] at hm
    exact (integrable_indicator_iff hs).mpr (integrableOn_const hm)
  refine ⟨C, fun {d t} hd h => ?_⟩
  have hr : Deck T d r C := deck_of_liquid ht hd
    (fun p => by dsimp [r]; split <;> norm_num) hi le_rfl
  refine (hr.scale h.wear).mono ?_ ?_ ?_
  · apply Continuous.measurable
    unfold Tilt.rebate
    fun_prop
  · intro p
    simp only [Tilt.rebate, Tilt.wear_zero, sub_zero, sub_nonneg]
    exact sub_le_sub_right (max_le_max le_rfl (sub_le_self _ h.wear)) _
  · intro p
    simpa [r, f, mul_ite] using t.rebate_bound ((g.tip i).read p) (g.wall p)

private lemma deck_rebate (ht : 0 < T) (l) :
    ∃ C, ∀ {d t}, 0 < d → Tilt.Safe t →
      Deck T d (fun p => g.rebate 0 l p - g.rebate t l p) (t.wear * C) := by
  induction l with
  | nil =>
    refine ⟨0, fun {d t} hd _ => ?_⟩
    simp only [rebate, sub_zero, mul_zero]
    exact Massing.zero.deck (fun _ => le_rfl) ht hd
  | cons i l ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := g.deck_arm ht i
    refine ⟨C₁+C₂, fun {d t} hd h => ?_⟩
    simp only [rebate, add_sub_add_comm, mul_add]
    exact (h₁ hd h).add (h₂ hd h)

/-- A wear penalty depending on overall connector scale, independently of
depth and of the other tilt parameters. -/
theorem normer_le (ht : 0 < T) :
    ∃ C, ∀ {d t}, 0 < d → Tilt.Safe t →
      T * (normer d (g.detector T 0) - normer d (g.detector T t))
        ≤ toll b t + t.wear * C := by
  obtain ⟨C, hC⟩ := g.deck_rebate ht Arm.all
  refine ⟨C, fun {d t} hd h => ?_⟩
  have hk := (g.massing_normer T hd Tilt.safe_zero Arm.all).sub
    (g.massing_normer T hd h Arm.all)
  unfold detector
  rw [← hk.value]
  simp only [kernel_all, add_sub_add_comm]
  exact ((g.deck_loss h ht hd).add (hC hd h)).le

end Aim

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
