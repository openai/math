module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Stage.Finite
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BoxBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.ThermalMaps
import OAI.NumberTheory.Langlands.EN.CapPair

/-!
# Accounting at a finite stage

The calibration balances: length and baseline squared speed of a row (over
the noise-letter contribution at unit temperature), not counting the digit
state. This file gives the exact formulas. Balances and debts are in absolute
units, proportional to rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] {M : Lab finiteKit} {D : ALab finiteKit}

namespace Box

variable (b : Box ι) (H : Geo finiteKit) (w : ℝ)

/-- Thermal length deficit (signed here as a loss). -/
def debtLen : ℝ :=
  w * b.logBins - lon (b.thermal H 1)

def debtSq (u : Option (Smooth ι M)) : ℝ :=
  w * b.logBins - dist (b.state H u 1) 0 ^ 2

variable [AddCommGroup B]

def netLen (m : Msg ι B M) (J : Mark ι B D) : ℝ :=
  w * volumeTerm m J.J - b.debtLen H w

def netSq (m : Msg ι B M) (J : Mark ι B D) : ℝ :=
  w * volumeTerm m J.J - b.debtSq H w m.smooth

lemma log_card_bin : Real.log (Nat.card b.Bin) = b.logBins := by
  rw [card_bin, Nat.cast_prod, Real.log_prod]
  rfl
  intros; positivity


variable {H w}

lemma debtLen_nonneg (g : Basic H w) : 0 ≤ b.debtLen H w := by
  have := g.split
  rw [debtLen, sub_nonneg, thermal_eq]
  apply (lon_average ..).trans
  rw [pre, lon_push, lon_tens, lon_anchor, lon_zero, add_zero, one_mul,
    g.rate, ← log_card_bin]

lemma debtLen_le (g : Basic H w) (u : Option (Smooth ι M)) :
    b.debtLen H w ≤ b.debtSq H w u := by
  have := g.split
  have := g.control
  rw [debtLen, debtSq, sub_le_sub_iff_left, ← W_zero]
  apply (pow_le_pow_left₀ dist_nonneg (norm_W_le ..) 2).trans
  simpa using (b.caps_thermal (H := H) zero_le_one).norm_sq_le

lemma debtSq_nonneg (g : Basic H w) (u : Option (Smooth ι M)) :
    0 ≤ b.debtSq H w u :=
  (b.debtLen_nonneg g).trans (b.debtLen_le g u)

lemma debtSq_le (H : Geo finiteKit) (w) (u : Option (Smooth ι M)) :
    b.debtSq H w u ≤ w * b.logBins :=
  sub_le_self _ (sq_nonneg _)


end Box

variable [AddCommGroup B] {H : Geo finiteKit} {w : ℝ}
  {m : Msg ι B M} {J : Mark ι B D}

namespace Stage.Valid

variable {s : Stage ι B} (hs : s.Valid m J)

include hs in
lemma logR (g : Basic H w) (hm : m.Valid) (hv : J.Valid)
    {R P : Lab finiteKit} {e : Lab.Gate s.a.C.lab (R.prod (D.lab.prod P))}
    (he : s.a.IsChart J e) :
    rate H R = rate H s.b.noise.lab + w * (volumeTerm m J.J - s.b.logBins) := by
  have := hv.lattice
  have mp := s.b.mesh_pos hm.pos
  have me := (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => mp i)).ne'
  have bp : (Nat.card s.b.Bin : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have dp : (Nat.card s.b.Depth : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have rp : (Nat.card R : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [g.rate, g.rate, volumeTerm, vol_relIndex_grid mp hs.covers.le, s.b.prod_blur m.σ,
    mul_div_mul_right _ _ me, ← he.card hs.covers, Real.log_div rp dp]
  change _ = w * Real.log (Nat.card s.b.Noise) + _
  rw [Box.card_noise, Nat.cast_mul, Real.log_mul bp dp, Box.log_card_bin]
  ring


variable {S T : ℝ} {x y : State H D.lab}
include hs

lemma lon_input (hx : OK w m J T x) :
    lon (s.input m J T x) = T * (rate H s.b.noise.lab + s.b.netLen H w m J) + lon x := by
  have := hx.good.control
  obtain ⟨_, _, e, he⟩ := hs.covers.exists_chart hx.mark
  rw [input, lon_push, lon_tens, ← lon_push e, he.push_signal hx.caps,
    lon_tens, lon_tens, lon_anchor, lon_zero,
    hs.logR hx.good.toBasic hx.msg hx.mark he,
    hx.good.state_lon _ _ hx.nonneg, Box.lon_state, Box.netLen, Box.debtLen]
  ring

lemma dist_input (hx : OK w m J S x) (hy : Caps D y 0 T) :
    dist (s.input m J S x) (s.input m J T y) ^ 2 =
      (T - S) ^ 2 * (rate H s.b.noise.lab + s.b.netSq H w m J) + dist x y ^ 2 := by
  have := hx.good.control
  obtain ⟨_, _, e, he⟩ := hs.covers.exists_chart hx.mark
  rw [input, input, dist_push, dist_tens_sq, ← dist_push e,
    he.push_signal hx.caps, he.push_signal hy, dist_tens_sq, dist_tens_tens_right,
    dist_anchor, mul_pow, sq_abs, Real.sq_sqrt (rate_nonneg ..),
    hs.logR hx.good.toBasic hx.msg hx.mark he,
    hx.good.state_dist _ _ hx.nonneg hy.le, mul_pow, sq_abs, Box.netSq, Box.debtSq]
  ring

lemma dist_digit (hx : OK w m J T x) (hy : Caps D y 0 T) :
    dist (s.input m J T x) (s.input m J T y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hs.dist_input hx hy]; simp

lemma input_zero (g : Good H w) (hv : J.Valid) :
    s.input m J 0 (0 : State H D.lab) = 0 := by
  have := g.control
  rw [input, (g.state_ray _ _).2,
    ((hs.covers.caps_signal hv (caps_zero _ _)).eq_anchor), anchor_zero, zero_tens_zero,
    push_zero]

lemma norm_input (hx : OK w m J T x) :
    dist (s.input m J T x) 0 ^ 2 =
      T ^ 2 * (rate H s.b.noise.lab + s.b.netSq H w m J) + dist x 0 ^ 2 := by
  rw [← hs.input_zero hx.good hx.mark, hs.dist_input hx (caps_zero ..)]
  simp

end Stage.Valid

variable {S T t : ℝ} {x y : State H D.lab}

omit [Fintype ι] in
lemma OK.mix (hx : OK w m J S x) (hy : Caps D y 0 T) (h : 0 ≤ t) (h' : t ≤ 1) :
    OK w m J ((1 - t) * S + t * T) (interp x y t) :=
  ⟨hx.good, hx.msg, hx.mark, by simpa using hx.caps.mix hy h h'⟩

lemma Stage.Valid.interp_input {s : Stage ι B} (hs : s.Valid m J)
    (hx : OK w m J S x) (hy : Caps D y 0 T) (h : 0 ≤ t) (h' : t ≤ 1) :
    interp (s.input m J S x) (s.input m J T y) t =
      s.input m J ((1 - t) * S + t * T) (interp x y t) := by
  have := hx.good.control
  obtain ⟨_, _, e, he⟩ := hs.covers.exists_chart hx.mark
  unfold Stage.input
  rw [← push_interp, interp_tens,
    (hx.good.state_ray _ _).1.interp hx.nonneg hy.le h h']
  congr 2
  apply push_injective e
  rw [push_interp, he.push_signal hx.caps, he.push_signal hy,
    he.push_signal (hx.mix hy h h').caps, interp_tens, interp_tens, interp_self]
  rw [interp_anchor _ _ _ _ h h']


section Calibration

variable [ThermalAPI] {ε : ℝ}

lemma Box.debtLen_est (g : Compression.Good H w) {b : Box ι}
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hb : b.Good ε) :
    |b.debtLen H w + w * (Fintype.card ι * cLen H w)| ≤
      thermalC * dimCost ι * ε ^ (1 / 16 : ℝ) * w := by
  have h := g.thermal.length b (M := finiteKit.unit) none he he' hb zero_le_one
  rw [Box.lon_state, mul_one, mul_one, abs_sub_comm, mul_add, add_sub_right_comm] at h
  exact h

omit [AddCommGroup B] in
lemma Box.debtSq_est (g : Compression.Good H w) (hm : m.Valid) {b : Box ι}
    (hs : b.Supports m.smooth) (he : 0 ≤ ε) (he' : ε ≤ 1) (hb : b.Good ε) :
    |b.debtSq H w m.smooth + w * correction H w m| ≤
      thermalC * dimCost ι * ε ^ (1 / 16 : ℝ) * w := by
  have h := g.thermal.calibrated b m hm hs he he' hb zero_le_one
  rw [one_pow, mul_one, mul_one, abs_sub_comm, mul_add, add_sub_right_comm] at h
  exact h

end Calibration

lemma OK.trial (hx : OK w m J T x) (t : Trial ι B M) :
    OK w (t.msg m) (t.mark J) T x :=
  ⟨hx.good, t.msg_valid hx.msg, t.mark_valid hx.mark, hx.caps⟩

namespace Trial

def netLen (t : Trial ι B M) (H) (w) (m : Msg ι B M) (J : Mark ι B D) :=
  t.stage.b.netLen H w (t.msg m) (t.mark J)

def netSq (t : Trial ι B M) (H) (w) (m : Msg ι B M) (J : Mark ι B D) :=
  t.stage.b.netSq H w (t.msg m) (t.mark J)

/-- Error bound for calibration per unit rate. -/
def drift (ι : Type) (ε : ℝ) :=
  Nat.card ι * (2 * ε) + thermalC * dimCost ι * ε ^ (1 / 16 : ℝ)

variable {t : Trial ι B M} {ε : ℝ} [Finite B]

lemma Good.vol (ht : t.Good m J ε) (hm : m.Valid) (hv : J.Valid)
    (he : 0 ≤ ε) (he' : ε ≤ 1 / 2) :
    |volumeTerm (t.msg m) (t.mark J).J - volumeTerm m J.J| ≤ Nat.card ι * (2 * ε) := by
  have := hv.lattice
  have h : 0 < J.J.vol / ∏ i, m.σ i :=
    div_pos (IsML.vol_pos _) (Finset.prod_pos (fun i _ => hm.pos i))
  unfold volumeTerm
  change |Real.log ((J.J.push t.change (.refl B)).vol / ∏ i, m.σ i) - _| ≤ _
  rw [IsML.vol_push, mul_div_assoc, Real.log_mul (abs_ne_zero.mpr (Units.ne_zero _)) h.ne',
    add_sub_cancel_right]
  exact ht.change.log_det_abs hm.pos he he'

private lemma bookkeeping {x y z c α β w : ℝ} (hw : 0 ≤ w)
    (h : |x - y| ≤ α) (k : |z + w * c| ≤ β * w) :
    |w * x - z - w * (y + c)| ≤ (α + β) * w := by
  rw [show w * x - z - w * (y + c) = (x - y) * w - (z + w * c) by ring, add_mul]
  refine (abs_sub ..).trans (add_le_add ?_ k)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right h hw

variable [ThermalAPI]

lemma Good.ledger (ht : t.Good m J ε) (hm : m.Valid) (hv : J.Valid)
    (g : Compression.Good H w) (he : 0 ≤ ε) (he' : ε ≤ 1 / 2) :
    |t.netLen H w m J - w * backLen H w m J.J| ≤ drift ι ε * w ∧
    |t.netSq H w m J - w * cal H w m J| ≤ drift ι ε * w := by
  have v := ht.vol hm hv he he'
  have he'' : ε ≤ 1 := he'.trans (by norm_num)
  exact ⟨bookkeeping g.pos.le v (Box.debtLen_est g he he'' ht.box),
    bookkeeping g.pos.le v (Box.debtSq_est g hm ht.valid.supports he he'' ht.box)⟩

open _root_.Filter Topology

omit [Fintype ι] [ThermalAPI] in
lemma tendsto_drift : Tendsto (drift ι) (𝓝 0) (𝓝 0) := by
  have h : Continuous (drift ι) := by unfold drift; fun_prop (disch := norm_num)
  have hz : drift ι 0 = 0 := by simp [drift, Real.zero_rpow]
  simpa only [hz] using h.tendsto 0


end Trial

open _root_.Filter Topology

/-- Limit over trials from a vanishing error bound. -/
lemma trials_tendsto_of {X : Type*} [PseudoMetricSpace X] {f : Trial ι B M → X} {x : X}
    {e : ℝ → ℝ} (he : Tendsto e (𝓝 0) (𝓝 0))
    (bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : Trial ι B M,
      t.Good m J ε → dist (f t) x ≤ e ε) :
    Tendsto f (trials m J) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have sm : ∀ᶠ ε in 𝓝[>] 0, ε ≤ (1 / 2 : ℝ) ∧ e ε < δ :=
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2)).and
      (he.eventually (gt_mem_nhds hd))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, he', le, lt⟩ := ((eventually_mem_nhdsWithin).and sm).exists
  change 0 < ε at he'
  filter_upwards [eventually_good he'] with t ht
  exact (bound ε he' le t ht).trans_lt lt

variable [Finite B] [ThermalAPI]

lemma Good.tendsto_netLen (g : Good H w) (hm : m.Valid) (hv : J.Valid) :
    Tendsto (fun t : Trial ι B M => t.netLen H w m J) (trials m J)
      (𝓝 (w * backLen H w m J.J)) :=
  trials_tendsto_of (e := fun ε => Trial.drift ι ε * w)
    (by simpa using Trial.tendsto_drift (ι := ι) |>.mul_const w)
    (fun _ he he' _ ht => (ht.ledger hm hv g he.le he').1)

lemma Good.tendsto_netSq (g : Good H w) (hm : m.Valid) (hv : J.Valid) :
    Tendsto (fun t : Trial ι B M => t.netSq H w m J) (trials m J)
      (𝓝 (w * cal H w m J)) :=
  trials_tendsto_of (e := fun ε => Trial.drift ι ε * w)
    (by simpa using Trial.tendsto_drift (ι := ι) |>.mul_const w)
    (fun _ he he' _ ht => (ht.ledger hm hv g he.le he').2)

lemma OK.tendsto_len (hx : OK w m J T x) :
    Tendsto (fun t : Trial ι B M =>
      lon (t.input m J T x) - T * rate H t.stage.b.noise.lab) (trials m J)
      (𝓝 (calLen w m J T x)) := by
  rw [calLen, mul_right_comm, mul_comm _ w]
  refine (((hx.good.tendsto_netLen hx.msg hx.mark).mul_const T).add_const _).congr' ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  dsimp [Trial.netLen, Trial.input]
  rw [ht.valid.lon_input (hx.trial t)]
  ring

lemma OK.tendsto_sq (hx : OK w m J T x) :
    Tendsto (fun t : Trial ι B M =>
      dist (t.input m J T x) 0 ^ 2 - T ^ 2 * rate H t.stage.b.noise.lab) (trials m J)
      (𝓝 (calSq w m J T x)) := by
  rw [calSq, mul_right_comm, mul_comm _ w]
  refine (((hx.good.tendsto_netSq hx.msg hx.mark).mul_const _).add_const _).congr' ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  dsimp [Trial.netSq, Trial.input]
  rw [ht.valid.norm_input (hx.trial t)]
  ring

lemma OK.tendsto_pair (hx : OK w m J S x) (hy : Caps D y 0 T) :
    Tendsto (fun t : Trial ι B M =>
      dist (t.input m J S x) (t.input m J T y) ^ 2 -
        (T - S) ^ 2 * rate H t.stage.b.noise.lab)
      (trials m J) (𝓝 (calPair w m J S x T y)) := by
  rw [calPair, mul_right_comm, mul_comm _ w]
  refine (((hx.good.tendsto_netSq hx.msg hx.mark).mul_const _).add_const _).congr' ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  dsimp [Trial.netSq, Trial.input]
  rw [ht.valid.dist_input (hx.trial t) hy]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
