module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
import OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst.RibbonMarginal
import OAI.NumberTheory.Langlands.PNT.Sharp.SharpWindows
import OAI.NumberTheory.Langlands.PNT.Relative

/-!
# The pooled balance law for ribbons

By `RibbonMarginal`, it suffices to control marginal ratios pointwise
on the support with respect to the uniform side density. The error
on each ratio uses only an absolute PNT error for the log-weighted
window; in particular we never impose a lower bound on width.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst

open Real Set Filter PNT Tiles Angular LeftMarginal Band
open scoped Classical

private def Large (B t : ℝ) : Prop :=
  ∀ a, t-1 ≤ a → 0 ≤ a ∧ 158 * B * exp (-a/2) * (1+a)^2 ≤ exp (-t/3)

private theorem threshold (B : ℝ) : ∃ C, ∀ t ≥ C, Large B t := by
  have h : Tendsto (fun a : ℝ => (1+a)/6) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ tendsto_id).atTop_div_const (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h
    |>.const_mul (158 * B * exp (1/2) * 36)).eventually
    (ge_mem_nhds (by simp : _ < (1:ℝ))))
  refine ⟨max (A+1) 1,fun t ht a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  refine ⟨by linarith, ?_⟩
  have k := hA a (by linarith)
  change _ * (((1+a)/6)^2 * exp (-((1+a)/6))) ≤ 1 at k
  calc
    _ = 158 * B * exp (1/2) * 36 * (((1+a)/6)^2 * exp (-((1+a)/6))) *
        exp (-((1+a)/3)) := by
          rw [show -a/2 = (1/2 - (1+a)/6) + (-((1+a)/3)) by ring, sub_eq_add_neg,
            exp_add,exp_add]
          ring
    _ ≤ _ := (mul_le_of_le_one_left (exp_pos _).le k).trans (exp_le_exp.mpr (by linarith))

private def win (s : Side) (c : Band) (x : ℝ) : Set ℝ :=
  {t | x + step s t ∈ c.times}

private theorem window (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
    {x : ℝ} (hx : x ∈ b.times) :
    ∃ a, Band.gap s b c - 1 ≤ a ∧ a + c.w ≤ Band.gap s b c + 1 ∧
      Window a (a + c.w) (win s c x) := by
  obtain ⟨p,q⟩ := hx
  have := hb.ws
  have := hc.ws
  cases s
  · refine ⟨c.t - x, by rw [Band.gap]; linarith, by rw [Band.gap]; linarith, ?_⟩
    have : win .low c x = Ioc (c.t-x) (c.t-x+c.w) := by
      ext; simp [win,step,times]; constructor <;> intro <;> constructor <;> linarith
    rw [this]
    exact .Ioc (by linarith [hc.wp])
  · refine ⟨x - c.t - c.w, by rw [Band.gap]; linarith, by rw [Band.gap]; linarith, ?_⟩
    have : win .high c x = Ico (x-c.t-c.w) (x-c.t-c.w+c.w) := by
      ext; simp [win,step,times]; constructor <;> intro <;> constructor <;> linarith
    rw [this]
    exact .Ico (by linarith [hc.wp])

variable {K : Sky} {r : Ribbon K} {B : ℝ}

private def wt (r : Ribbon K) : Nat.Primes → ℝ :=
  {p | K.good p ∧ K.frob p ∈ r.D.H}.indicator (fun _ => 1)

private def err (s : Side) (b c : Band) : ℝ := exp (-Band.gap s b c / 3) / (b.w * c.w)

variable {s : Side} {b c : Band} {P : Finset Nat.Primes}
  (law : PrimeLaw B r.D)
  (hb : b.Good) (hc : c.Good) (cv : Covers K P (Band.gap s b c))
  (hg : Large B (Band.gap s b c))

include hc cv in
private theorem sum_win {z : K.Z} (hz : z.2 ∈ r.carrier)
    (hsub : win s c z.1.toAdd ⊆ Icc (Band.gap s b c-1) (Band.gap s b c+1)) :
    ∑ p : P, ratio (spray s P p) (r.slot s.flip c).thick z =
      level r c * primes.mass (wt r) (win s c z.1.toAdd) := by
  unfold spray
  rw [Finset.sum_coe_sort P (fun p => ratio (shot s p) (r.slot s.flip c).thick z), Size.mass, Finset.mul_sum]
  refine sum_extend (bddAbove_Icc.mono hsub) (fun p hp => cv.all p (hsub hp)) ?_
  intro p hp
  have eq := ratio_eq r hc (d := shot s p) (s := s) rfl hz
  rw [eq,delay_shot,omega_shot]
  simp +contextual [mul_comm, shot, wt, cv.good p hp, win, indicator]

include law hb hc cv hg

private theorem marginal (z : K.Z) (hz : (r.slot s b).thick z ≠ 0) :
    |(∑ p : P, ratio (spray s P p) (r.slot s.flip c).thick z) - c.m| ≤
      err s b c * c.m := by
  obtain ⟨a,ha,ha',hw⟩ := window s hb hc (r.mem_support hz).1
  rw [sum_win hc cv (r.mem_support hz).2 (hw.upper.trans (Icc_subset_Icc ha ha'))]
  obtain ⟨a0,e⟩ := hg a ha
  have e := (Sharp.mass (w := wt r) law hw a0).trans e
  rw [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at e
  have sl : level r c * (c.w * r.D.factor⁻¹) = c.m := by
    unfold level; field_simp [hc.wp.ne', r.D.pos.ne']
  nth_rw 1 [← sl]
  rw [← mul_sub, abs_mul, abs_of_pos (pos r hc)]
  refine (mul_le_mul_of_nonneg_left e (pos r hc).le).trans ?_
  unfold level err
  have : r.D.factor * b.w ≤ 1 :=
    (mul_le_mul r.D.le hb.ws hb.wp.le (by norm_num)).trans (by norm_num)
  have eb := hb.wp
  have ec := hc.wp
  have em := hc.mp
  field_simp
  exact this

private theorem cap :
    Bound (spray s P) (r.slot s b) (r.slot s.flip c) (b.m*c.m) (1+err s b c) where
  pos := mul_pos hb.mp hc.mp
  side := fun _ => rfl
  on i := ⟨⟨cv.good _ i.property, Nat.zero_lt_one⟩,r.short hb _,r.short hc _⟩
  bound := ⟨(1+err s b c)*c.m, by rw [slot_mass r hb]; exact le_of_eq (by ring), fun z hz =>
    by linarith only [le_of_abs_le (marginal law hb hc cv hg z hz)]⟩

private theorem pool {S : Static} {F : Surface K S} (hf : F.Sound) :
    Balanced F (spray s P) (r.slot s b) (r.slot s.flip c) (b.m*c.m) (err s b c) := by
  refine balanced hf (cap law hb hc cv hg) ?_ ?_
  · have h := cap (s := s.flip) (P := P) law hc hb (by simpa) (by simpa)
    rw [Side.flip_flip, mul_comm c.m, err, gap_flip, mul_comm c.w] at h
    exact h
  · have e : (1-err s b c) * (b.m*c.m) = s.mass (r.slot s b).thick * ((1-err s b c) * c.m) :=
      (mul_left_comm ..).trans (congrArg (· * _) (slot_mass r hb s).symm)
    rw [e]
    refine lower (fun i _ => rfl) (.of_forall (fun z hz => ?_))
    linarith only [neg_le_of_abs_le (marginal law hb hc cv hg z hz)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.RibbonEst

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon

open RibbonEst

public theorem theorem_proved : Theorem := by
  intro B
  obtain ⟨C,hC⟩ := threshold B
  refine ⟨C,fun F r law hf => ?_⟩
  exact {
    mass := slot_mass r
    other := slot_other r
    pooled := fun _ _ _ hb hc _ cv h => pool law hb hc cv (hC _ h) hf
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
