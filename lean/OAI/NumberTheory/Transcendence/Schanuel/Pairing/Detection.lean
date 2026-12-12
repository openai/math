module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Center
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Innovations

import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay

/-!
# Detection proof

The arithmetic pairing on template systems detects disk centers.

1. Realize GHZ in the extension of `exprPairs` using wires, a shear and dilution.
2. Construct readers with inner-circle samples; use the recovery
   theorem for disks.
3. Use arithmetic ribbon comparison for paired terms.
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Circuit CAT ShiftedLattice GHZ Calibration

/-!
### GHZ by wires and shear
-/

section
variable [Sound] [HasCellAction]

lemma wire_tail {ι : Type} {W : Env ι} (T : System W) {X : ThermalReg W.thermalScale} (hx : X.Warm)
    (a : ℝ) {δ M : ℝ} (hM : 0 < M) (hm : 100 * (X.rate * a^2) ≤ M * δ) :
    dist (T.ghz X a a) (clip (T.ghz X a a) (basePt _) M) ≤ δ := by
  rw [show basePt _ = T.ghz X 0 0 from (T.ghz_zero X).symm]
  refine le_of_mul_le_mul_left ((decay_clip
    (T.call_decay hx le_rfl le_rfl) (T.call_decay hx le_rfl le_rfl) M).trans ?_) hM
  rw [T.dist_ghz_sq hx le_rfl le_rfl]
  exact le_trans (le_of_eq (by ring)) hm

variable [Stabilize.{1, 1}] [Disk.HasSystem]

section
variable {ι : Type} {W : Env ι} [Disk.AtHeat W] (T : System W) {X : ThermalReg W.thermalScale}

def seat : Seat W T.motor where
  sit := T.embed
  isometry := T.isometry_embed
  wMap := T.wMap_embed
  pack := T.embed_pack
  gate := T.embed_run
  cold := T.embed_cold

/-- Read off GHZ as one factor after taking the midpoint with the shear. -/
lemma shear_mid (hx : X.Warm) (c : ∀ b, Config (X b)) (m : unitInterval)
    (hm : (m:ℝ) = 1/2) {a b d : ℝ} (hab : a ≤ b) (hd : d = 2*b - a) :
    let g := fun s t => StateLimit.pure T.motor (T.motor.ghz X s t)
    chord (g a a ⊠ g d d) (run (shear X c) (g a a ⊠ g d d)) m =
      g a b ⊠ run (wing X c) (g b d) := by
  dsimp only
  simp only [← StateLimit.pure_pack, ← StateLimit.pure_run,
    ← (StateLimit.isometry_pure _).map_chord]
  apply congrArg
  apply T.injective_embed
  simp only [T.embed_chord, T.embed_run, T.embed_pack, T.embed_ghz,
    ← Stable.pure_pack, ← Stable.pure_run, ← Stable.pure_chord]
  rw [T.shear_chord hx c (by linarith) m hm.le, hm,
    show a + 1/2 * (d-a) = b by linarith,
    show d - 1/2 * (d-a) = b by linarith]

end

variable {p : Plan} {f : SelectedScales p} {X : Rack}

variable (T : ∀ i s, System (f.env i s)) (w : Waist p)

def seats : Seats f (canonical f T) := fun i s => seat (T i s)

variable [HasInterchange] (hf : f.Focus)

/-- Wires via layout criterion. Uniform clipping tolerance from template tails. -/
lemma wire (sx : p.Sized X) (wx : ∀ᶠ n in p.U, (X.post p n).Warm)
    (a : ℕ → ℝ) {D : ℝ} (hb : ∀ᶠ n in p.U, (X.post p n).rate * (a n)^2 ≤ D) :
    (exprPairs (seats T) w hf).Pairs X (.ghz _ _ _ a a) := by
  apply PairClass.Pairs.of_admissiblePair
  let t (n b) := a n * p.t n b
  refine ExprApprox.of_layout sx _ (fun i s => (T i s).ghz _ (a (f.n i)) (a (f.n i)))
    (.of_forall fun i s => (T i s).embed_ghz ..) (.atom t ?_) ?_ ?_
  · exact Plan.Budget.tiny (.of_forall fun n => by
      simpa only [mul_zero, abs_zero] using ((p.t_small n).const_mul (a n)).abs)
  · filter_upwards [f.eventually wx] with i hi s
    exact (T i s).play_wire hi _
  · intro δ hd
    obtain ⟨M, hM⟩ := exists_gt (max 0 (100*D / δ))
    have pm := lt_of_le_of_lt (le_max_left ..) hM
    refine ⟨M, pm.le, ?_⟩
    filter_upwards [f.eventually wx, f.eventually hb] with i hi hb s
    exact wire_tail (T i s) hi _ pm ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans
      ((div_le_iff₀ hd).mp ((le_max_right ..).trans hM.le)))

/-- The full pairing criterion for GHZ from the midpoint of wires. -/
lemma pairsDyadic : (exprPairs (seats T) w hf).PairsDyadic := by
  rintro X sx dy a b ⟨D, hD⟩
  have wx := sx.warm dy
  let c n := 2*b n - a n
  have ha : ∀ᶠ n in p.U, (X.post p n).rate * (a n)^2 ≤ D := by
    filter_upwards [wx, hD] with n hx hd
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hx.nonneg).trans hd.2
  have hc : ∀ᶠ n in p.U, (X.post p n).rate * (c n)^2 ≤ 5*D := by
    filter_upwards [wx, hD] with n hx hd
    apply le_trans _ (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
    conv_rhs => rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hx.nonneg
    unfold c; linarith only [sq_nonneg (2*a n + b n)]
  have pack := (wire T w hf sx wx a ha).pack (wire T w hf sx wx c hc)
  let half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  classical
  -- a shear on good racks; otherwise identity
  let conf (n) (h : (X n).Dyadic) b := Classical.choice (h.nonempty_config b)
  let l (n) : ∀ b, (X.prod X) n b ≃ (X.prod X) n b :=
    if h : (X n).Dyadic then fun b => (conf n h b).shear else fun _ => .refl _
  let wag (n) : X.post p n ⇝ X.post p n :=
    if h : (X n).Dyadic then wing _ (conf n h) else idG
  let y : Family f (canonical f T) X :=
    fun i s θ => run (wag (f.n i)) (Family.ghz f (canonical f T) X b c i s θ)
  apply PairClass.fromShearMidpoint (y := y) pack (pack.perm l) half
  filter_upwards [f.eventually (wx.and hD)] with i hi s θ
  dsimp only [Family.perm, Family.run, Perm.act, Family.pack, y, Family.ghz, wag, l]
  rw [dite_eq_left hi.1.dyadic, dite_eq_left hi.1.dyadic]
  exact shear_mid (T i s) hi.1 (conf _ hi.1.dyadic) half rfl hi.2.1 rfl

end

/-!
### The nilpotent reading
-/

open scoped Topology

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {X : Rack}

def innerPhases (θ : ℕ → Circle) : Phases := fun b => (true, θ b)

lemma innerPhases_tip (θ : ℕ → Circle) :
    (innerPhases θ).tip = (true, limUnder cloud θ) := by
  exact tendsto_nhds_unique (Phases.tendsto_tip _) <|
    tendsto_const_nhds.prodMk_nhds (show Tendsto θ cloud (𝓝 (limUnder cloud θ)) from
      (cloud.map θ).le_nhds_lim)

/-- Physical radius of the inner sample circle. -/
def innerRad (w : Waist p) (n : ℕ) : ℝ := Real.exp (- w.S n)

lemma Scene.valid {g : Program X} {α : ℝ} {i s} (h : Scene f w X g α i s) :
    Winding.Valid (p.sky (f.n i)) (X (f.n i)) (innerRad w (f.n i)) (via f X g i s) 1 := by
  refine Winding.Valid.iff_fare.mpr fun θ => ?_
  have hz b : ‖(innerRad w (f.n i) : ℂ) * (θ b : ℂ)‖ ≤ 1 := by
    rw [innerRad, ← Phase.z_true]
    exact Phase.norm_z_le_one (w.S_pos _).le _
  exact ⟨.of_bound (h.mono fun b hb => hb.1.norm _ (hz b)),
    .of_bound (h.mono fun b hb => hb.2.norm _ (hz b))⟩

lemma Scene.thin {g : Program X} {α : ℝ} {i s} (h : Scene f w X g α i s) :
    Winding.Thin (p.sky (f.n i)) (X (f.n i)) (via f X g i s) (Width.total w (f.n i)) α :=
  h.mono fun _ hb x y => ⟨hb.1.degree x y, hb.2.degree x y⟩

open Width

lemma widthOK (w : Waist p) {ε c L : ℝ} (hp : 0 < ε) (he : ε ≤ 1)
    (hc : 1 ≤ c) (hl : 1 ≤ L) :
    ∀ᶠ n in p.U,
      Winding.WidthOK (p.sky n) (blocks p n) (span w n) (w.S n / 5) (c * p.K n) L ε := by
  filter_upwards [narrow w (show 0 < ε^2/L by positivity) c, long_enough w (1000 * L^3/ε^2)]
    with n hs hn
  have hu : 0 < w.S n / 5 := div_pos (w.S_pos n) (by norm_num)
  exact ⟨hu, by nlinarith [w.S_lt n], hl, hp, he, hs, .of_forall hn⟩

def middle (p : Plan) (n : ℕ) : Fin (blocks p n) :=
  ⟨_ / 2, Nat.div_lt_self (NeZero.pos _) (by decide)⟩

section
variable [Sound] [HasCellAction]

/-- Encoding for disk recovery. -/
def Expr.song (u : Expr f w X) (i : f.I) (s : p.P) :
    Winding.ModeSeries.{1} (f.env i s) (X.post p (f.n i)) :=
  ⟨_, innerRad w (f.n i), fun a => a.input i s, fun a => via f X a.gate i s, u.term⟩

/-- Tune the degree fraction budget using the entire support. -/
lemma Expr.song_tuned (u : Expr f w X) (hf : f.Focus) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s, ∃ B a, (u.song i s).Tuned (total w (f.n i)) ε B a := by
  have h : ∀ᶠ B in atTop, ∀ a ∈ u.term.support,
      ∀ᶠ i in f.V, ∀ s, dist (a.input i s) (basePt _) ≤ B := by
    rw [Finset.eventually_all]
    intro a _
    obtain ⟨A, ha⟩ := a.bound
    filter_upwards [eventually_ge_atTop A] with _ hb
    exact ha.mono fun _ i s => (i s).trans hb
  obtain ⟨B, hb, h⟩ := ((eventually_ge_atTop 1).and h).exists
  rw [← Finset.eventually_all] at h
  have pos := u.term.size_pos
  let d := ε^2/16 / (u.term.size * B^2)
  have hd : 0 < d := by unfold d; positivity
  have cost : d * u.term.size * B^2 ≤ ε^2/16 := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (by positivity)).le
  have k : ∀ᶠ i in f.V, ∀ a ∈ u.term.support, ∀ s, Scene f w X a.gate d i s :=
    u.term.support.eventually_all.mpr fun a _ => a.binds.1.scene hf hd
  filter_upwards [h, k] with i hi ki s
  exact ⟨B, d, hb, hd, cost, fun a m => hi a m s,
    fun a m => (ki a m s).valid.mono hb, fun a m => (ki a m s).thin⟩

/-- Gate evaluation at phases agrees with the atom realization. -/
lemma Atom.turn_eq (a : Atom f w X) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ,
      Winding.turn (innerRad w (f.n i)) θ (via f X a.gate i s) (a.input i s) =
        a.val i s (innerPhases θ) := by
  filter_upwards [a.binds.1.scene hf zero_lt_one, a.binds.agreement] with i hi ki s θ
  apply Winding.Valid.turn_eq_run (hi s).valid
  exact (ki s (innerPhases θ)).mono fun b hb => hb.trans (by
    unfold evalAt innerPhases innerRad
    rw [Phase.z_true])

lemma Expr.song_point (u : Expr f w X) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ, (u.song i s).point θ = u.sample i s (innerPhases θ) := by
  filter_upwards [u.term.support.eventually_all.mpr fun a _ => a.turn_eq hf] with i hi s θ
  exact Term.interp_congr _ fun a m => hi a m s θ

def Atom.roll (a : Atom f w X) (i : f.I) (s : p.P) :
    Cell (f.env i s) (Window.beltP (blocks p (f.n i)) (span w (f.n i)) ◇ X.post p (f.n i)) :=
  Winding.wound (innerRad w (f.n i)) (total w (f.n i)) (via f X a.gate i s) (a.input i s)

/-- All modes; nilpotent version. -/
def Expr.roll (u : Expr f w X) (i : f.I) (s : p.P) :
    Cell (f.env i s) (Window.beltP (blocks p (f.n i)) (span w (f.n i)) ◇ X.post p (f.n i)) :=
  u.term.read (fun a => a.roll i s)

lemma Expr.strip_roll (u v : Expr f w X) (i : f.I) (s : p.P) :
    Strip (u.roll i s) (v.roll i s) (u.width + v.width) :=
  (u.sealed.strip (fun a => a.roll i s)).trans (v.sealed.strip (fun a => a.roll i s)).symm

/-- The reading of a single expression: middle-window innovation. -/
def Expr.slot (u : Expr f w X) (i : f.I) (s : p.P) :
    Cell (f.env i s) (Window.rackP (span w (f.n i)) ◇ X.post p (f.n i)) :=
  Window.scan (middle p (f.n i)) (u.roll i s)

def reading (u v : Expr f w X) (i : f.I) (s : p.P) : ℝ :=
  dist (u.slot i s) (v.slot i s)

section
variable [Stabilize.{1, 1}] [Disk.HasSystem] [Winding.Recovery.{1}]

lemma estimate (u : Expr f w X) (hf : f.Focus) {ε c : ℝ}
    (hp : 0 < ε) (he : ε ≤ 1) (hc : 1 ≤ c) :
    ∀ᶠ i in f.V, ∀ s G, Fit u ε (c * p.K (f.n i)) i s G →
      dist (Stable.pure (cellO (f.env i s) (Window.rackP (span w (f.n i)))) ⊠ G 0)
        (Stable.pure (u.slot i s)) ≤ 1000 * ε := by
  filter_upwards [u.song_tuned hf hp, u.song_point hf,
      f.eventually (widthOK w hp he hc (le_max_right u.width 1))]
    with i tuned pt ok s G fit
  obtain ⟨B, a, t⟩ := tuned s
  refine Winding.Recovery.estimate (p := middle p (f.n i)) ok t ?_ rfl
  refine ⟨fit.hol, ⟨_, fun z _ => (fit.strip z).mono (le_max_left ..)⟩,
    fun z h => fit.calm z h.le, fun θ => ?_⟩
  rw [pt s]
  simpa only [innerPhases_tip, Phase.shrink_true] using fit.sample (innerPhases θ)

lemma reads (u v : Expr f w X) (hf : f.Focus) :
    Reads u v (reading u v) := by
  intro ε c hp he hc
  filter_upwards [estimate u hf hp he hc, estimate v hf hp he hc] with i hi ki s G H g h
  have d := (dist_dist_dist_le ..).trans (add_le_add (hi s G g) (ki s H h))
  rw [dist_pack_left, Stable.dist_pure] at d
  exact d.trans_eq (by ring)

end

/-!
### Arithmetic comparison
-/

open ModeTests

lemma Atom.ribbon (a : Atom f w X) (hf : f.Focus) :
    ModeExpr f w X (innerRad w) (total w) a.roll := by
  refine ModeExpr.wire _ _ _ a.snug a.binds.1 ?_
  filter_upwards [a.plays, a.binds.1.scene hf zero_lt_one] with i hi ki s
  exact ⟨_, hi s, (ki s).valid.pushes_wound _ _⟩

lemma ribbon (hf : f.Focus) (u : Term (Atom f w X)) :
    ModeExpr f w X (innerRad w) (total w) (fun i s => u.read (fun a => a.roll i s)) := by
  induction u with
  | leaf a t => exact (a.ribbon hf).shift t
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

variable [Law]

lemma sync (u v : Expr f w X) (sx : p.Sized X) (hf : f.Focus) (hm : Matched f) :
    Sync f (reading u v) := by
  intro ε he
  refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
  have ht : Tendsto (fun i => reading u v i s - reading u v i t) f.V (𝓝 0) :=
    Law.compare f w X (innerRad w) (blocks p) (span w) (middle p)
      hm sx (fun _ => Real.exp_pos _) (.of_forall blocks_le) (span_fits w)
      u.roll v.roll (ribbon hf u.term) (ribbon hf v.term)
      _ (.of_forall (u.strip_roll v)) s t
  filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ he)] with x hx
  simpa only [Real.dist_eq, sub_zero] using hx

variable [Stabilize.{1, 1}] [Disk.HasSystem] [Winding.Recovery.{1}]

lemma readers (w : Waist p) (hf : f.Focus) (hm : Matched f) :
    Readers f w :=
  fun _ sx u v => ⟨_, sync u v sx hf hm, reads u v hf⟩

end

public theorem ClosedPairs.Universal.of_estimates
    [HasInterchange] [ModeTests.Law] [Winding.Recovery.{1}] : ClosedPairs.Universal := by
  intro _ _ _ _ p f hf hm T w
  exact ⟨_, (readers w hf hm).detect (pairsDyadic T w hf)⟩

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
