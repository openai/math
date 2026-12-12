module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Rates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideal
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IdealAlignment


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation VolumeComparison Puiseux CompositeHeights
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
  {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
  {K : Type} [Field K] {ι : Type} {k η : ℝ} {n : ℕ}

open AnnularComparison Equiv Matrix Filter ModeEstimates
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- Mode register. -/
abbrev ModeEstimates.reg (F : ThermalInput) (k η : ℝ) (n : ℕ) : Safe F.C.mood :=
  (modes k η n F.B).safe F.C.mood

variable {z : TestBlocks V} {L : WindingLayout z a} {D N : ℕ} {W : ℝ} {S : Bool → ℝ}

/-- Determinant/entry bound for ideal sweep block, at a tent. -/
def Tent.peak (t : Tent V) (z : TestBlocks V) : ℕ :=
  ArithmeticLayout.trillBound z.rank
    (Finset.univ.sup fun j => Finset.univ.sup fun h => Finset.univ.sup fun i =>
      (t.matrices z j h i).natAbs)

namespace WindingLayout

abbrev stageAx (L : WindingLayout z a) (F : ThermalInput) (k η : ℝ) (n : ℕ) : Safe F.C.mood :=
  Rect.ax (F.page n L.X) (F.page n L.Y) (ModeEstimates.reg F k η n)

variable {e : ℕ+} {j : I}

def sweepPerm (L : WindingLayout z a) (F : ThermalInput) (t : Tent V) (k η : ℝ) (n : ℕ) (β : Perm L.X) (i : F.ι) :
    Perm (L.stageAx F k η n i) :=
  L.sharp t β (pageLen F.B n) i (count k η n F.B i)

def LoopData.ballad (m : L.LoopData t e) (F : ThermalInput) (p : a.Choice j) (k η : ℝ) (n : ℕ) (s : ℂ)
    (i : F.ι) (w : ℂ) : GL (L.stageAx F k η n i) ℂ :=
  m.face p k η n F.B i s w

namespace LoopData

structure Acoustic (m : L.LoopData t e) (p : a.Choice j) (F : ThermalInput) (k η : ℝ) (n : ℕ)
    (s : ℂ) (hd : Depth t S) (v : t.Eye) (P A : ℝ) : Prop where
  polished : (hd.annulusPair v e).Polished F (L.stageAx F k η n) (m.ballad F p k η n s) A
  deck (c : Perm L.C) (g : Perm L.X) (hg : Commute (L.winding c) g) :
    (hd.annulusPair v e).Deck F (F.page n L.X) (F.page n L.Y) (ModeEstimates.reg F k η n)
      (m.ballad F p k η n s) (rowMap (pageLen F.B n) g)
  fast (hp : a.Acts p t.g) :
    Accurate F (L.stageAx F k η n)
      (fun i => (m.ballad F p k η n s i (hd.annulusPair v e).root).val)
      (L.sweepPerm F t k η n (L.beta t p s v.z))
  back (hp : a.Acts p t.g) :
    Accurate F (L.stageAx F k η n)
      (fun i => (m.ballad F p k η n s i (hd.annulusPair v e).root)⁻¹.val)
      (fun i => (L.sweepPerm F t k η n (L.beta t p s v.z) i)⁻¹)
  paint :
    let β := L.beta t p s v.z
    Paint F n (ModeEstimates.reg F k η n) (L.sweepPerm F t k η n β)
      (fun g => AnnularComparison.Ready L.K (L.rack.tabulate β) L.rack.flat.toEquiv g (t.peak z))
  soft : Soft (hd.annulusPair v e) P k η n A

end LoopData

theorem ideal_eq_soloist (rev : Bool) (β : Perm L.X) :
    L.ideal t β rev = L.rack.soloist β false rev (t.matrices z) := by
  cases rev <;> rfl

theorem ideal_ready (rev : Bool) (β : Perm L.X) :
    AnnularComparison.Ready L.K (L.rack.tabulate β) L.rack.flat.toEquiv (L.ideal t β rev) (t.peak z) := by
  rw [ideal_eq_soloist]
  unfold Tent.peak
  apply ArithmeticLayout.IdealAlignment.ready
  refine ⟨fun i => (t.g.L.chord _).det, fun i j k => ?_⟩
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup_of_le (Finset.mem_univ j) (Finset.le_sup_of_le (Finset.mem_univ k) le_rfl))

theorem sweepPerm_paint (F : ThermalInput) (k η : ℝ) (n : ℕ) (β : Perm L.X) :
    Paint F n (ModeEstimates.reg F k η n) (L.sweepPerm F t k η n β)
      (fun g => AnnularComparison.Ready L.K (L.rack.tabulate β) L.rack.flat.toEquiv g (t.peak z)) :=
  paint_sector (F := F) n ((ModeEstimates.single k η n F.B).safe F.C.mood)
    (L.ideal t β) (fun rev => ideal_ready rev β)

namespace LoopData

variable {m : L.LoopData t e} {p : a.Choice j} {F : ThermalInput} {s : ℂ} {hd : Depth t S} {v : t.Eye} {P A : ℝ}

lemma Acoustic.deckOne (h : m.Acoustic p F k η n s hd v P A) :
    (hd.annulusPair v e).Deck F (F.page n L.X) (F.page n L.Y) (ModeEstimates.reg F k η n)
      (m.ballad F p k η n s) 1 :=
  (h.deck 1 1 (Commute.one_right _)).one

lemma audible (hd : Depth t S) (hs : ‖s‖ < t.rs) {w : ℂ} (hw : w ∈ (hd.annulusPair v e).shell) :
    t.Audible e s w :=
  ⟨hs, fun h => ((hd.annulusPair v e).norm_pow_pos hw).ne' (by
      rw [h, norm_zero, zero_pow (hd.annulusPair v e).e.pos.ne']),
    hw.2.trans_lt t.c'_rw⟩

/-- Same as `Listen.deck`. -/
def Spun (m : L.LoopData t e) (p : a.Choice j) : Prop :=
  ∀ (s w w' : ℂ) (_h : t.Audible e s w) (_hw : w ^ e.val = w' ^ e.val),
    ∃ n : ℤ, ∀ (cold : Perm L.C) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
      let P := pm ℂ (L.turn (L.winding cold ^ n) l v d)
      m.listen p s w' l v d = P * m.listen p s w l v d * P⁻¹

/-- The deck lemma, at the raw face level so it applies to both
PairedAnnuli.Deck and PriceSelection.Rim.Deck. -/
lemma Spun.deck (h : m.Spun p)
    (B : ι → ℕ) (hd : Depth t S) (v : t.Eye) (k η : ℝ) (n : ℕ)
    (hs : ‖s‖ < t.rs) (c : Perm L.C) (g : Perm L.X) (hg : Commute (L.winding c) g) :
    let b := hd.annulusPair v e
    ∀ i z, z ∈ b.shell → ∀ w, w ∈ b.shell → z ^ (b.e : ℕ) = w ^ (b.e : ℕ) →
      ∃ d : Perm (pageReg B n L.X i), Commute d (rowMap (pageLen B n) g i) ∧
        let P : GL (L.tab k η n B i) ℂ := pm ℂ (Rect.turn d)
        P * m.face p k η n B i s z = m.face p k η n B i s w * P := by
  intro b i z' hz w _ eq
  obtain ⟨r, hk⟩ := h s z' w (audible hd hs hz) eq
  refine ⟨rowMap _ (L.winding c ^ r) i, ?_, ?_⟩
  · exact (hg.zpow_left r).map
      (MulAction.toPermHom _ (Fin (pageLen B n i) → L.X))
  · exact (eq_mul_inv_iff_mul_eq.mp (hk c (pageLen B n) i (count k η n B i))).symm

open scoped Matrix.Norms.L2Operator

/-- Tone hypothesis common to Listen and Amplified. -/
def HasTone (m : L.LoopData t e) (p : a.Choice j) (N W : ℝ) : Prop :=
  ∀ (s w : ℂ) (_h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
    m.Tone p s w l v d ((N * d + W) * (1 - Real.log (‖w‖ ^ e.val)))

lemma HasTone.polished (h : m.HasTone p N W)
    (hh : ∀ (s w : ℂ) (_h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (x y),
      DifferentiableAt ℂ (fun z : ℂ × ℂ => (m.listen p z.1 z.2 l v d).val x y) (s,w))
    (hs : ‖s‖ < t.rs) (ha : 0 ≤ A)
    (low : ∀ᶠ i in F.b.U, (N:ℝ) * count k η n F.B i + W ≤ A / F.b.t i) :
    (hd.annulusPair v e).Polished F (L.stageAx F k η n) (m.ballad F p k η n s) A := by
  have hol (i) (x y) (w : ℂ) (hw : w ∈ (hd.annulusPair v e).shell) :
      DifferentiableAt ℂ (fun w => (m.ballad F p k η n s i w).val x y) w :=
    (hh s w (audible hd hs hw) (pageLen F.B n) i (count k η n F.B i) x y).comp w
      ((differentiableAt_const s).prodMk differentiableAt_id)
  refine ⟨ha, fun i w hw => ?_,
    fun i x y _ hw => (hol i x y _ hw).continuousAt.continuousWithinAt,
    fun i x y _ hw => (hol i x y _ ((hd.annulusPair v e).domain_subset_shell hw)).differentiableWithinAt,
    ?_⟩
  · exact (congrArg _ (h s w (audible hd hs hw) (pageLen F.B n) i (count k η n F.B i)).det).trans norm_one
  · filter_upwards [low] with i hi w hw
    have tone := h s w (audible hd hs hw) (pageLen F.B n) i (count k η n F.B i)
    have hlog : 0 ≤ 1 - Real.log (‖w‖ ^ e.val) := sub_nonneg.mpr <| le_trans
      (Real.log_nonpos (by positivity) (hw.2.trans (hd.annulusPair v e).right_le)) zero_le_one
    rw [PairedAnnuli.growth, ← div_mul_eq_mul_div]
    have le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi hlog)
    exact ⟨tone.cost.trans le, tone.inverse.trans le⟩

theorem Listen.acoustic [Stave] (h : m.Listen p N W) (hn : 0 < N)
    (hd : Depth t S) (hf : ModeEstimates.Fit k η S D) {J : ℝ} (hF : At F J) (hj : 0 ≤ J) (hl : J ≤ D)
    (v : t.Eye) (hs : ‖s‖ < t.rs) (n : ℕ) :
    m.Acoustic p F k η n s hd v (ModeEstimates.fee t D N) (ModeEstimates.rad J N k η n) := by
  have soft := Stave.soft hd hf N n hj hl v e
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c,hc,decay⟩ := Stave.fuelDecay hf.k_gt hf.pos n F W hp
  have tone : m.HasTone p N W := h.tone
  have spun : m.Spun p := h.deck
  refine ⟨tone.polished h.hol hs soft.nonneg (Stave.fuelGrowth hf.k_gt hf.pos n F W hp.le hj hF),
    spun.deck F.B hd v k η n hs, fun ok => ⟨c,hc,?_⟩,
    fun ok => ⟨c,hc,?_⟩, sweepPerm_paint .., soft⟩ <;>
    filter_upwards [decay] with i hi <;>
    have approximatesPermutation := h.approximatesPermutation ok s v.z hs v.spec (pageLen F.B n) i (count k η n F.B i)
  · exact approximatesPermutation.fast.trans (Real.exp_le_exp.mpr hi)
  · exact approximatesPermutation.back.trans (Real.exp_le_exp.mpr hi)

open Real

theorem tone_raw [Stave] (hk : 1 < k) (he : 0 < η) (n N : ℕ) (W : ℝ) :
    ∀ᶠ b in atTop, ∀ {j : I} (p : a.Choice j), m.HasTone p N W →
      ∀ (S : ℝ) (s w : ℂ), t.Audible e s w → ‖w‖ ^ e.val ∈ Set.Icc (exp (-S)) 1 →
      let g := m.face p k η n Nat.succ b s w
      (√((2:ℝ)^n * b.succ))⁻¹ * max (posLog ‖g.val‖) (posLog ‖g⁻¹.val‖) ≤
        (8 / √2 * (N+1)) * (1+S) * η * √(log k) := by
  filter_upwards [Stave.tickGrowth hk he n W (N := (N:ℝ)) (Nat.cast_nonneg _)] with
    b hb j p h S s w ha hw
  dsimp only
  rw [← tick_div_replica, div_mul_eq_mul_div]
  have tone := h s w ha (pageLen Nat.succ n) b (count k η n Nat.succ b)
  generalize hi : 1 - log (‖w‖ ^ e.val) = r at tone
  have rr : 0 ≤ r := hi ▸ sub_nonneg.mpr <| le_trans
    (log_nonpos (by positivity) hw.2) zero_le_one
  have hr : r ≤ 1 + S := by
    rw [← hi, ← sub_neg_eq_add]
    exact sub_le_sub_left ((log_exp _).symm.trans_le (log_le_log (exp_pos _) hw.1)) _
  have cheap : 0 ≤ ModeEstimates.rad 1 N k η n := by
    unfold ModeEstimates.rad
    have : 0 < k := zero_lt_one.trans hk
    have := uMac_pos hk n
    positivity
  calc
    _ ≤ ModeEstimates.rad 1 N k η n * (1+S) / (√2)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left (max_le
        (posLog_le_posLog ((show (-1 : ℝ) ≤ 0 by norm_num).trans (norm_nonneg _)) tone.cost)
        (posLog_le_posLog ((show (-1 : ℝ) ≤ 0 by norm_num).trans (norm_nonneg _)) tone.inverse)) (VolumeComparison.tick_pos b).le) ?_
      rw [posLog, log_exp, mul_max_of_nonneg _ _ (VolumeComparison.tick_pos b).le, mul_zero, ← mul_assoc]
      exact max_le (mul_nonneg cheap (rr.trans hr)) (mul_le_mul hb hr rr cheap)
    _ = _ := by rw [← div_mul_eq_mul_div, Stave.choir.rad_raw _ _ hk]; ring

/-- Literal raw λ log-positive cost on any allowed compact vertical annulus.
Use in particular inside a annulusPair. Uniform also in horizontal
argument, choices with shared charge bound, etc., at fixed k,η,n,N,W. -/
theorem listen_raw [Stave] (hk : 1 < k) (he : 0 < η) (n N : ℕ) (W : ℝ) :
    ∀ᶠ b in atTop, ∀ {j : I} (p : a.Choice j), m.Listen p N W →
      ∀ (S : ℝ) (s w : ℂ), t.Audible e s w → ‖w‖ ^ e.val ∈ Set.Icc (exp (-S)) 1 →
      let g := m.face p k η n Nat.succ b s w
      (√((2:ℝ)^n * b.succ))⁻¹ * max (posLog ‖g.val‖) (posLog ‖g⁻¹.val‖) ≤
        (8 / √2 * (N+1)) * (1+S) * η * √(log k) := by
  filter_upwards [tone_raw (m := m) hk he n N W] with b h j p listen
  exact h p listen.tone

end LoopData
end WindingLayout

omit [Digit] in
/-- In signal units of width v. -/
lemma ModeEstimates.Soft.volume {P A : ℝ} {b : PairedAnnuli} (h : Soft b P k η n A)
    {v : ℝ} (hv : 0 < v) :
    b.allowance A ≤ uSig k n v * (P * (η / v)) := by
  refine h.cheap.trans_eq ?_
  unfold uSig
  field_simp

omit [Digit] in
lemma ModeEstimates.At.one {F : ThermalInput} (h : ∀ᶠ i in F.b.U, F.b.t i = F.b.step i) : At F 1 :=
  h.mono fun _ hi => by rw [hi, one_mul]

variable [NumberField K] {X : ℝ} {q : ArithmeticGates t l} {φ : K →+* qbar} {i : I}
    {p : a.Choice i} {F : ThermalInput} {s : ℂ}

theorem ArithmeticGates.Receipt.acoustic [Stave] (r : q.Receipt φ N X) (j : J)
    (hp : a.TunedIn p t.g)
    (hd : Depth t S) (hf : ModeEstimates.Fit k η S D) (hF : At F 1)
    (v : t.Eye) (hs : ‖s‖ < t.rs) (n : ℕ) :
    (q.loopData j).Acoustic p F k η n s hd v (ModeEstimates.fee t D N) (ModeEstimates.rad 1 N k η n) :=
  (r.listen j p hp).acoustic r.N_pos hd hf hF zero_le_one
    (by exact_mod_cast hf.d_pos) v hs n

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
