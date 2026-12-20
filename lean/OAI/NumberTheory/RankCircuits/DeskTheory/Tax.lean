module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Current
public import OAI.NumberTheory.RankCircuits.DeskTheory.Fresh
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

def span (b : Band) (t : ℝ) :=
  max 0 (Real.log ((b.b / (1-t)) / (b.a / (1+t))))

lemma span_zero (b : Band) : span b 0 = b.ell := by
  simpa [span,Band.ell] using max_eq_right b.ell_pos.le

lemma span_limit (b : Band) : Tendsto (span b) (𝓝[>] 0) (𝓝 b.ell) := by
  rw [← span_zero]
  apply tendsto_nhdsWithin_of_tendsto_nhds
  change ContinuousAt (span b) 0
  have := b.pos
  have := b.pos'
  unfold span
  fun_prop (disch := positivity)

namespace Reel

variable (A : Arena C v.2)
include A

lemma mask_tax_cost {y : Config S K Ω} (hy : y.Valid) (b : Band) (f : Ω → 𝓞 K)
    (hf : y.Holds 0 f) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    C.cost (.fin v) (y + mask b f (r*t) r) ≤
      C.cost (.fin v) (y + mask b f 0 r) + r*t*span b t := by
  let z : Sensor K Ω := ⟨b,f,0,r⟩
  let z' := { z with center := r*t }
  have ht1 := mul_pos hr ht
  have ht2 := (mul_lt_of_lt_one_right hr ht')
  have old : 0 ∈ Set.Ioo z.minus z.plus := by simp [z, Sensor.minus, Sensor.plus,hr]
  have new : 0 ∈ Set.Ioo z'.minus z'.plus := ⟨sub_neg.mpr ht2,add_pos ht1 hr⟩
  have g (u : ℝ) : (mask (S := S) b f u r).Good := good_mask.mpr hr.le
  have h := A.add_shift_sensor (ts := 0) (z := z)
    ⟨hy.add (g 0),by simp⟩ (by simp [mask,z]) old (by simpa using hf.add) ht1.le
  dsimp only at h
  rw [show { z with center := z.center + r*t } = z' from by simp [z,z']] at h
  have hi : z'.hi 0 = b.b / (1-t) := by
    simp [z',z,Sensor.hi,Sensor.minus, show r - r*t = (1-t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  have lo : z'.lo 0 = b.a / (1+t) := by
    simp [z',z,Sensor.lo,Sensor.plus, show r*t+r = (1+t)*r by ring]
    exact mul_div_mul_right _ _ hr.ne'
  specialize h new
  rw [A.base ((hy.add (g 0)).add (g (r*t))), A.base (hy.add (g 0)), hi, lo] at h
  refine le_trans ?_ h
  rw [add_right_comm]
  exact C.mono _ (hy.add (g (r*t))) (g 0)

lemma Stock.mask_tax (hx : x.Stock) {T : Config S K α} (hT : T.Good)
    (b : Band) (f : α → 𝓞 K) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    x.price .cold (T + mask b f t 1) ≤ x.price .cold (T + mask b f 0 1) + t * span b t := by
  have g (u) : (T + mask b f u 1).Good := hT.add (by simp)
  apply le_of_tendsto_of_tendsto (hx.cold_limit (.fin v) (g t))
    ((hx.cold_limit (.fin v) (g 0)).add_const _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← show r*t*span b t / r = t * span b t by field_simp, ← add_div,
    div_le_div_iff_of_pos_right hr]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ ((g _).scale hr.le))
    ((hx.roll.tendsto _ ((g _).scale hr.le)).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  simp only [Shot.bill,trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right,trial_cfg,
    map_add,scale_mask,mul_zero,mul_one,pull_mask,← add_assoc]
  exact mask_tax_cost A (hx.roll.trial_valid (hT.scale hr.le) hs) b (f ∘ x.port)
    ((hx.ported hs).comp f).add hr ht ht'

lemma Stock.family_tax (hx : x.Stock) {I : Type} (b : I → Band) (f : I → α → 𝓞 K)
    (s : Finset I) {T : Config S K α} (hT : T.Good)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    x.price .cold (T + ∑ i ∈ s, mask (b i) (f i) t 1) ≤
      x.price .cold (T + ∑ i ∈ s, mask (b i) (f i) 0 1) + t * ∑ i ∈ s, span (b i) t := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | @insert i s hi ih =>
    have m := hx.mask_tax A
      (T := T + ∑ j ∈ s, mask (b j) (f j) 0 1)
      (hT.add (by simp)) (b i) (f i) ht ht'
    rw [add_right_comm T _ (mask _ _ t _), add_right_comm T _ (mask _ _ 0 _)] at m
    simp only [Finset.sum_insert hi, ← add_assoc]
    rw [mul_add, ← add_assoc]
    exact (ih (hT.add (by simp))).trans (add_le_add_left m _)

lemma Ready.array_loss (hx : x.Ready) {I : Type} [Fintype I]
    (b : I → Band) (f : I → α → 𝓞 K) :
    x.loss (array S b f) ≤ ∑ i, (b i).ell := by
  apply ge_of_tendsto (tendsto_finsetSum _ fun i _ => span_limit (b i))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  apply le_of_mul_le_mul_left _ ht.1
  refine le_of_add_le_add_left ((hx.slope good_array t).trans ?_)
  simpa [array] using hx.family_tax A b f Finset.univ good_zero ht.1 ht.2

lemma Ready.mask_loss (hx : x.Ready) (b : Band) (f : α → 𝓞 K) :
    x.loss (mask b f 0 1) ≤ b.ell := by
  simpa [array] using hx.array_loss A (fun _ : Unit => b) (fun _ => f)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
