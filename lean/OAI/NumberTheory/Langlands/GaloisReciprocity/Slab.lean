module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.SlabLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy
import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.BetaWindow
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# The slab law

Use the jump identity for disjoint energy costs. For slabs the correlation
is a function of time, so reduce immediately to the wave marginal. For a
fixed prime-power time and a short window of radius u, its mass is bounded
by the atomic weight plus O(u).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.MeasureTheory ArithmeticIntersections TimeGroup Set

private lemma disp_time (K : Sky) (p : Nat.Primes) (j : ℕ) (k : K.G) :
    (K.disp p j k).1.toAdd = j * Real.log p.val := by
  simp [Sky.disp]

/-- Contact of matching slabs. -/
theorem Sky.contact_slab (K : Sky) (p : Nat.Primes) (j : ℕ) (l r : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    let τ := j * Real.log p.val
    let F : Profile K.G := Profile.slab l r c
    let G : Profile K.G := Profile.slab (l+τ) (r+τ) c
    K.contact p j F G = Real.log p.val * c * F.moment := by
  intro τ F G
  rw [Sky.contact, mul_assoc, Profile.moment, ← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z.1.toAdd ∈ Ioc l r
  · have hg (k) : G (z * K.disp p j k) = c := by
      have hm : z * K.disp p j k ∈ rect (l+τ) (r+τ) univ := by
        simpa [disp_time, τ, mem_Ioc] using h
      exact (Profile.bar_mem _ _ hm).trans (max_eq_left hc)
    simp [hg, scale]; ring
  · have e : F z = 0 := Profile.bar_notMem _ _ (fun hh ↦ h hh.1)
    simp [e]

variable {K : Sky}

private lemma slab_mem {l r c : ℝ} {z : K.Z} (h : Profile.slab l r c z ≠ 0) :
    z.1.toAdd ∈ Ioc l r :=
  by_contra fun hn ↦ h (Profile.bar_notMem _ _ (fun hm ↦ hn hm.1))

private lemma slab_moment_le {l r c b : ℝ} (hl : l < r) (hr : r ≤ b) (hc : 0 ≤ c) :
    (Profile.slab (G := K.G) l r c).moment ≤ Real.exp b * c * (r-l) := by
  let F : Profile K.G := Profile.slab l r c
  calc
    _ ≤ Real.exp b * F.mass := by
      rw [Profile.moment, Profile.mass, ← integral_const_mul]
      apply integral_mono_of_nonneg _ (F.integrable.const_mul _)
      · filter_upwards with z
        by_cases h : F z = 0
        · exact le_of_eq (show Real.exp _ * F z = _ by rw [h]; ring)
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((slab_mem h).2.trans hr)) (F.nonneg _)
      · exact .of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le (F.nonneg _)
    _ = _ := by rw [Profile.mass_slab, max_eq_left (sub_nonneg.mpr hl.le), max_eq_left hc]; ring

private lemma slab_corr (z : K.Z) (τ l r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    let u := r-l
    let F : Profile K.G := Profile.slab l r c
    let G : Profile K.G := Profile.slab (l+τ) (r+τ) c
    corr F.signal G.signal z ≤
      ({z : K.Z | z.1.toAdd ∈ Icc (τ-u) (τ+u)}).indicator
        (fun _ ↦ Real.exp ((τ+u)/2) * c * F.moment) z := by
  intro u F G
  rw [corr]
  by_cases h : z ∈ {z : K.Z | z.1.toAdd ∈ Icc (τ-u) (τ+u)}
  · rw [indicator_of_mem h, Profile.moment_eq_mass_weight, Profile.mass,
        ← integral_const_mul]
    refine integral_mono_of_nonneg
      (.of_forall fun x ↦ mul_nonneg (F.signal.nonneg _) (G.signal.nonneg _))
      ((F.weight 1).integrable.const_mul _) ?_
    filter_upwards with x
    have hg : G (x*z) ≤ c := by
      rw [Profile.coe_bar, indicator]
      split <;> simp [hc]
    rw [Profile.signal_apply, Profile.signal_apply, Profile.weight_apply, one_mul]
    calc
      _ = Real.exp (z.1.toAdd/2) * G (x*z) * (Real.exp x.1.toAdd * F x) := by
        rw [mul_mul_mul_comm, ← Real.exp_add,
          show x.1.toAdd/2 + (x*z).1.toAdd/2 = z.1.toAdd/2 + x.1.toAdd by
            simp; ring, Real.exp_add]
        ring
      _ ≤ _ := by
        have := G.nonneg_apply (x*z)
        have := F.nonneg_apply x
        have := h.2
        gcongr
  · rw [indicator_of_notMem h]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards with x
    by_cases hf : F x = 0
    · simp [hf]
    by_cases hg : G (x*z) = 0
    · simp [hg]
    obtain ⟨h1,h2⟩ := slab_mem hf
    obtain ⟨h3,h4⟩ := slab_mem hg
    simp at h3 h4
    exact (h ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩).elim

private lemma int_slab_corr (μ : Measure K.Z) (m : Nat.Primes × ℕ+)
    {b C c l r : ℝ} (hl : l < r) (hr : r ≤ b) (hu : r-l ≤ 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hμ : μ {z | z.1.toAdd ∈ Icc (primeTime m - (r-l)) (primeTime m + (r-l))} ≤
      ENNReal.ofReal (primeWeight m + C * (r-l))) :
    let τ := primeTime m
    let F : Profile K.G := Profile.slab l r c
    let G : Profile K.G := Profile.slab (l+τ) (r+τ) c
    ∫ z, corr F.signal G.signal z ∂μ ≤
      K.contact m.1 m.2 F G +
      ((primeWeight m + 2*C) * Real.exp (τ/2) * c * (Real.exp b * c)) * (r-l)^2 := by
  intro τ F G
  let u := r-l
  let w := primeWeight m
  have hup : 0 < u := sub_pos.mpr hl
  change u ≤ 1 at hu
  have hw : 0 < w := primeWeight_pos _
  let S := {z : K.Z | z.1.toAdd ∈ Icc (τ-u) (τ+u)}
  let M := Real.exp ((τ+u)/2) * c * F.moment
  have hm : 0 ≤ F.moment := F.moment_nonneg
  have hM : 0 ≤ M := by unfold M; positivity
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
  have hfin : μ S ≠ ⊤ := (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  have he : Real.exp (u/2) ≤ 1+u := by
    rw [← neg_neg (u/2), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(u/2)))
      (show 0 ≤ 1+u from by positivity)
    nlinarith only [this, mul_nonneg hup.le (sub_nonneg.mpr hu)]
  have hw' : w * Real.exp (τ/2) = Real.log m.1.val := by
    dsimp [w, τ, primeWeight]
    rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero,
      mul_one, logPrime]
  calc
    _ ≤ ∫ z, S.indicator (fun _ ↦ M) z ∂μ := by
      refine integral_mono_of_nonneg ?_ ((integrable_indicator_iff hS).mpr
        (integrableOn_const hfin)) (.of_forall fun z ↦ slab_corr z τ l r hc)
      exact .of_forall fun z ↦ integral_nonneg fun x ↦
        mul_nonneg (F.signal.nonneg _) (G.signal.nonneg _)
    _ ≤ (w+C*u) * M := by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq
          (ENNReal.toReal_ofReal (show 0 ≤ w+C*u from by positivity))) hM
    _ = ((w+C*u)*Real.exp (u/2)) * Real.exp (τ/2) * c * F.moment := by
      dsimp [M]; rw [add_div, Real.exp_add]; ring
    _ ≤ (w + (w+2*C)*u) * Real.exp (τ/2) * c * F.moment := by
      gcongr
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      nlinarith only [mul_nonneg (mul_nonneg hC hup.le) (sub_nonneg.mpr hu)]
    _ = K.contact m.1 m.2 F G + (w+2*C)*u * Real.exp (τ/2) * c * F.moment := by
      have e : K.contact m.1 m.2 F G = Real.log m.1.val * c * F.moment :=
        Sky.contact_slab _ _ _ l r hc
      rw [e, ← hw']; ring
    _ ≤ K.contact m.1 m.2 F G + (w+2*C)*u * Real.exp (τ/2) * c *
        (Real.exp b * c * u) := by
      gcongr
      exact slab_moment_le hl hr hc
    _ = _ := by dsimp [w, u]; ring

open FundamentalCurve

variable [WaveTheory.{0}] [HaveLevelWave] [HavePureJump]
    {B : Base} [B.Valid] {T : Tower B} [T.Valid]

namespace Backdrop

/-- Loss at disjoint splitting. -/
theorem slot_loss (d : Backdrop T) (F G : Profile d.sky.G)
    (hF : d.sky.energy F ≠ ⊤) (hG : d.sky.energy G ≠ ⊤)
    (hd : ∀ᵐ z ∂d.sky.κ, F z = 0 ∨ G z = 0) :
    Integrable (corr F.signal G.signal) (Wave.omega d.q.G) ∧
    d.sky.slotIntercept F + d.sky.slotIntercept G - d.sky.slotIntercept (F+G) =
      ∫ z, corr F.signal G.signal z ∂(Wave.omega d.q.G) := by
  have hd' : ∀ᵐ z ∂d.sky.κ, F.signal z * G.signal z = 0 := by
    filter_upwards [hd] with z hz
    rcases hz with h|h <;> simp [h]
  obtain ⟨-, hi, he⟩ := (Tower.motion_wave d.q).cost.pureJump_disjoint
    (HavePureJump.level (Tower.Valid.level d.q))
    F.signal.isSignal G.signal.isSignal hF hG hd'
  refine ⟨hi, ?_⟩
  rw [← Profile.coe_add, ← Profile.signal_add, poleCost_signal,
    poleCost_signal, poleCost_signal] at he
  have he' : d.sky.slotIntercept (F+G) =
      d.sky.slotIntercept F + d.sky.slotIntercept G -
      ∫ z, corr F.signal G.signal z ∂(Wave.omega d.q.G) := he
  rw [he', sub_sub_cancel]

theorem slab [HaveMesh] (d : Backdrop T) : d.sky.SlabLaw where
  regular := d.regular_slab
  mix p _ j hj a b c hc := by
    let m : Nat.Primes × ℕ+ := ⟨p, ⟨j,hj⟩⟩
    have ht := primeTime_pos m
    have hw := primeWeight_pos m
    obtain ⟨C,hC,δ,hδ,H⟩ := betaMeasure_window m
    refine ⟨(primeWeight m + 2*C) * Real.exp (primeTime m/2) * c * (Real.exp b * c),
      by positivity, min (min δ 1) (primeTime m/2), by positivity, ?_⟩
    intro l r _ hl hr hu τ F G
    obtain ⟨⟨h1,h2⟩,h3⟩ := (show (r-l ≤ δ ∧ r-l ≤ 1) ∧ r-l ≤ primeTime m / 2 by
      simpa only [le_min_iff] using hu)
    have hd : ∀ᵐ z ∂d.sky.κ, F z = 0 ∨ G z = 0 := by
      refine .of_forall fun z ↦ or_iff_not_imp_left.mpr fun hf ↦ ?_
      by_contra hg
      have := (slab_mem hf).2
      have : l + primeTime m < z.1.toAdd := (slab_mem hg).1
      linarith
    rw [(d.slot_loss F G (d.regular_slab ..).2 (d.regular_slab ..).2 hd).2]
    refine int_slab_corr (K := d.sky) _ m hl hr h2 hc.le hC ?_
    have he := H (r-l) (sub_pos.mpr hl) h1
    have hs : Icc (primeTime m - (r-l)) (primeTime m + (r-l)) ⊆ Ioi 0 :=
      fun _ h ↦ (show 0 < primeTime m - (r-l) by linarith).trans_le h.1
    rw [← Wave.Laws.marginal (K := d.q.G),
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left hs,
      Measure.map_apply (by fun_prop) measurableSet_Icc] at he
    exact he

end Backdrop
end OAI.NumberTheory.Langlands.GaloisReciprocity
