module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Counting the row and thermal reserve energy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN Compression Real _root_.Filter

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c} {m : Micro} {l : m.Leaf} {x : Chip}

/-- Sufficient joint numerical conditions. -/
structure Ample [Fintype Leg] (h : Chassis c) (x : Chip) (m : Micro) : Prop where
  resonant : Resonant m
  wide : 2 ≤ m.lg
  short : (m.trunc : ℝ) ≤ m.lg
  load (l : m.Leaf) :
    ∑ r, (x.leafAmp m l)^2 * h.wt x m l r ≤ m.lg^40
  error : m.lg^20 * (10*m.soot*m.M) ≤ (4*m.peak^6)⁻¹

namespace Ample

variable [Fintype Leg] (a : Ample h x m)
include a

lemma spares : (Fintype.card m.Spare : ℝ) ≤ m.lg^2 := by
  simpa [Micro.Spare, sq] using mul_self_le_mul_self (by positivity) a.short

lemma box [ThermalAPI] {ι : Type} [Fintype ι] {G : Geo finiteKit}
    (hd : (Nat.card ι : ℝ) ≤ m.lg) (hg : Compression.Good G 1) (s : m.Spare) :
    dist ((m.box ι s).thermal G 1) 0 ^ 2 ≤ m.lg^3 := by
  have hz := hg.thermal.box (m.box ι s) zero_le_one
  apply le_trans hz.norm_sq_le
  rw [one_mul]
  apply le_trans hz.high.lon_le
  rw [one_mul, hg.rate, one_mul]
  change log (Nat.card (ι → Fin (((2 : ℕ+) ^ s.1.val).val * ((2 : ℕ+) ^ s.2.val).val))) ≤ _
  rw [Nat.card_fun, Nat.card_fin]
  simp only [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
    log_pow, Nat.cast_add]
  have h₁ : (s.1.val : ℝ) ≤ m.lg := le_trans (by exact_mod_cast s.1.isLt.le) a.short
  have h₂ : (s.2.val : ℝ) ≤ m.lg := le_trans (by exact_mod_cast s.2.isLt.le) a.short
  rw [pow_succ',sq]
  apply mul_le_mul hd _ (by positivity) m.lg_pos.le
  exact le_trans (mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
    (by nlinarith [a.wide])

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] {D : Vox R p C}
    (hq : D.choir.Valid) (hr : ∀ l r, Ripe m (h.msg D.tuner m l r))
include hq hr
variable [SpliceAPI]

lemma inTune {r : h.Row m l} {u : Traj p (h.Axis m l r)}
    (hs : u.Sane) (hb : u.Bounded m.coarse) :
    D.choir.InTune m (h.msg D.tuner m l r) u :=
  hq.inTune a.resonant (hr l r) hs hb

variable {S T : h.Songs p m l}

/-- Row variance is calibrated independently of the sane trajectory. -/
lemma same (hs : S.Clear) (ht : T.Clear) (r) :
    ((D.vibe S).row r).variance = ((D.vibe T).row r).variance := by
  have h₁ := a.inTune hq hr (r := r) (hs r).1 (hs r).2
  have h₂ := a.inTune hq hr (r := r) (ht r).1 (ht r).2
  exact congrArg (· + (m.hum (R := R) (G := D.geo) _).variance)
    (h₁.variance_eq.trans h₂.variance_eq.symm)

section
variable [ThermalAPI] [ThermalNaturalAPI]

lemma var (r) (hs : (S r).Sane) (hb : (S r).Bounded m.coarse) :
    ((D.vibe S).row r).variance ∈ Set.Icc (m.lg^4) (m.lg^12) := by
  have h₁ := (a.inTune hq hr hs hb).variance
  let ι := h.Axis m l r
  let b := m.hum (R := R) (G := D.geo) ι
  have hh : b.variance ≤ m.lg^11 := calc
    b.variance ≤ Fintype.card m.Spare * m.lg^3 := by
      rw [show b.variance = _ from hq.hum_variance m ι]
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun s _ => a.box (hr l r).dim_le (hq.good 1) s)
    _ ≤ m.lg^2 * m.lg^3 := mul_le_mul_of_nonneg_right a.spares (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ m.lg_gt.le (by decide)
  exact ⟨le_add_of_le_of_nonneg h₁.1 b.variance_nonneg,
    (add_le_add h₁.2 hh).trans (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left a.wide (by positivity))⟩

lemma rowPart (hs : S.Clear) :
    m.M^2 * ((D.vibe S).rowPart x).variance ≤ m.lg^59 := by
  rw [Vibe.rowPart_variance, Finset.mul_sum]
  refine le_trans (b := (∑ r, (x.leafAmp m l)^2 * h.wt x m l r) * m.lg^12) ?_ ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Vibe.rowBeam_variance]
    conv => lhs; rw [← mul_assoc (x.leafAmp m l ^ 2), ← mul_assoc, mul_left_comm,
      ← h.wt_eq x m l r]
    exact mul_le_mul_of_nonneg_left (a.var hq hr r (hs r).1 (hs r).2).2 (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right (a.load l) (by positivity))
    rw [← pow_add]; exact pow_le_pow_right₀ m.lg_gt.le (by decide)

lemma caliber (hs : S.Clear) (ht : T.Clear) : Mesh.Caliber x (D.vibe S) (D.vibe T) where
  taut := by
    apply Vibe.taut
    · rw [(hq.good 1).rate]
      change 0 < (1 : ℝ) * log (Nat.card Bool)
      apply mul_pos zero_lt_one
      apply log_pos
      norm_num
    · rw [Micro.nu, div_pow, le_div_iff₀ (by positivity), mul_comm, ← pow_mul]
      exact (a.rowPart hq hr hs).trans (pow_le_pow_right₀ m.lg_gt.le (by decide))
  same := a.same hq hr hs ht
  small := by
    change ∑ r, (m.M^2)^2 * ((D.vibe S).rowBeam x r).variance ≤ _
    rw [← Finset.mul_sum, ← Vibe.rowPart_variance, sq (m.M^2), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (a.rowPart hq hr hs) (sq_nonneg _)) ?_
    rw [Micro.peak, Micro.nu]
    exact le_of_eq (by field_simp)

end

variable [ShellAPI]

lemma see_row {r} (hs : (S r).Sane) (hs' : (S r).Bounded m.coarse)
    (ht : (T r).Sane) (ht' : (T r).Bounded m.coarse)
    {t} (h0 : 0 ≤ t) (he : (S r).See (T r) 1 t) :
    dist (((D.vibe S).row r).point t) (((D.vibe T).row r).point t) ≤ 10*m.soot*t := by
  let z := h.msg D.tuner m l r
  let b := (m.hum (R := R) (G := D.geo) (h.Axis m l r)).point t 1
  let p₀ (s : h.Songs p m l) := (D.choir.sing m z (s r)).point t 1
  let p₁ (s : h.Songs p m l) :=
    played (D.choir.model 1) z (s r).Λ (s r).M t
  change dist (p₀ S ⊗ₑ b) (p₀ T ⊗ₑ b) ≤ _
  have hc : p₁ S = p₁ T :=
    ((hq.player 1).moves (hr l r).valid).see_eq hs.step ht.step h0 he
  have h₁ : dist (p₀ S) (p₁ S) ≤ _ := (a.inTune hq hr hs hs').error 1 h0
  have h₂ : dist (p₀ T) (p₁ T) ≤ _ := (a.inTune hq hr ht ht').error 1 h0
  rw [← hc] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_tens_sq, dist_self, zero_pow (by decide), add_zero]
  apply pow_le_pow_left₀ dist_nonneg
  apply le_trans (dist_triangle _ (p₁ S) _)
  rw [dist_comm (p₁ S)]
  apply le_trans (add_le_add h₁ h₂)
  change 5*m.soot*t*√1 + 5*m.soot*t*√1 ≤ _
  rw [sqrt_one]
  exact le_of_eq (by ring)

lemma see (hs : S.Clear) (ht : T.Clear) {t} (h0 : 0 ≤ t)
    (he : S.Seen T (x.leafAmp m l * m.M^2 * t)) :
    dist (((D.vibe S).voltage x).point t) (((D.vibe T).voltage x).point t) ≤
      t / (4*m.peak^6) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Vibe.voltage_dist_sq (a.same hq hr hs ht)]
  rw [mul_assoc] at he
  calc
    _ ≤ (∑ r, (x.leafAmp m l)^2 * h.wt x m l r) * (10*m.soot*m.M*t)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r _
      have e := a.see_row hq hr (hs r).1 (hs r).2 (ht r).1 (ht r).2
        (by positivity) (he r)
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg e 2)
        (h.rate x m l r).prop.le)
      rw [h.wt_eq]
      exact le_of_eq (by ring)
    _ ≤ m.lg^40 * _ := mul_le_mul_of_nonneg_right (a.load l) (sq_nonneg _)
    _ = (m.lg^20 * (10*m.soot*m.M)*t)^2 := by ring
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right a.error h0) _

theorem onAir [ThermalAPI] [ThermalNaturalAPI] : D.OnAir h x m where
  resonant := a.resonant
  ripe := hr
  inTune _ _ _ := a.inTune hq hr
  var _ := a.var hq hr
  caliber := a.caliber hq hr
  see := a.see hq hr

end Ample

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.Filter Compression

theorem ample_eventually [ShellAPI] {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    (h : Chassis c) (x : Chip) :
    ∀ᶠ m in comap Micro.M atTop, Ample h x m := by
  apply all_big
  intro I U m b
  have H₁ : ∀ᶠ i in U.f, 3 * (m i).soot < 1 := by
    growth unfold [Micro.soot] [b.scale]
  have H₂ : ∀ᶠ i in U.f,
      (m i).lg^20 * (10*(m i).soot*(m i).M) ≤ (4*(m i).peak^6)⁻¹ := by
    growth unfold [Micro.peak, Micro.nu, Micro.soot] [b.scale]
  have T : Tendsto m U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr b
  filter_upwards [H₁,H₂, b.lg.eventually (eventually_ge_atTop 2), T.eventually ShellAPI.fire,
    b.microscopic zero_lt_one, b.lightweight x h] with i q err lg g s r
  refine ⟨⟨g,q⟩,lg,by simpa using s.trunc,?_,err⟩
  intro l
  rw [← Finset.mul_sum]
  have e := le_trans (r l).2 (pow_le_pow_right₀ (m i).lg_gt.le (show 6 ≤ 40 by decide))
  refine (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans ?_
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (r l).1)

theorem feedbackKit [ShellAPI] [RipeAPI] [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI] :
    FeedbackKit where
  feedback f hf := by
    intro _ _ _ h x
    filter_upwards [ample_eventually h x, RipeAPI.ripe_msg h f.tuner] with m a r
    intro _ _ _ _ _ _ _ _ D hd
    exact a.onAir (hf.consistent hd).choir (by rw [(hf.consistent hd).tuner]; exact r)

end OAI.NumberTheory.Langlands.LatticeModifications
