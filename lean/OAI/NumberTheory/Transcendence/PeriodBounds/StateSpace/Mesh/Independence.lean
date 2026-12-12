module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Grid
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Tail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Identity
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Comb

/-!
# Independence of grid choices

* `spot`: affine estimate in physical coordinates, tolerating
  a very large change from the point where we read the chart.
* For identity implementations, one can thus predict the jump
  up to a bounded error in grid units from just the top quarter (rounded up)
  of the digits (except on few sites).
* Now apply quantitative masking with coarse hint
  (`ThermalShift.forecast`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Bond ThermalShift OAI.NumberTheory.Transcendence.MixedTate.Interpolation

namespace Bond

variable [Digit]

theorem ticks (k : ℕ) (hk : 0 < k) {a b : ℕ → ℤ}
    (h : ∀ n, a n + (n / k : ℕ) ≤ b n) :
    Decays fun n => tick (a n) / tick (b n) := by
  apply (decay_tick.div k hk).mono
  intro n
  rw [tick_div, Real.norm_of_nonneg (tick_pos _).le]
  exact tick_strict.monotone (by have := h n; omega)

omit [Digit] in
-- Cf. FullBand.Verify.limit; not importing its larger/downstream dependencies.
theorem Decays.clear {f : ℕ → ℝ} (h : Decays f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, f n ≤ r := by
  obtain ⟨a,h⟩ := h
  filter_upwards [a.tendsto_fee.eventually (gt_mem_nhds hr)] with n hn
  exact ((le_abs_self _).trans (h n)).trans (le_of_lt hn)

end Bond

namespace Cube

variable [Digit] {ι : Type} [Fintype ι] {n : ℕ}

theorem mesh_tick (n : ℕ) :
    tick (n : ℤ) * mesh n = tick (-(n : ℤ)) := by
  rw [mesh, two_mul, pow_add, tick_neg, tick_nat]
  have := Digit.prime.pos
  field_simp

def physical (n : ℕ) (f : (ι → ℝ) → ι → ℝ) (z : ι → ℝ) :=
  tick (n : ℤ) • f ((tick (n : ℤ))⁻¹ • z)

def spot (g : Matrix ι ι ℝ) (f : (ι → ℝ) → ι → ℝ)
    (p : Equiv.Perm (box ι n)) (K : ℝ) (x : box ι n) : Prop :=
  ∀ z, dist x.xy z ≤ tick ((n/2 : ℕ) : ℤ) →
    dist ((p x).xy - g.mulVec (x.xy - z)) (physical n f z)
      ≤ K * tick (-(n : ℤ))

def blot (ι : Type) [Fintype ι] (K : ℝ) (n : ℕ) :=
  tarnish ι K n + edgeK ι * (1 + K) * (mesh n + tick ((n/2 : ℕ) : ℤ) / tick (n : ℤ))

theorem blot_decay (ι : Type) [Fintype ι] (K : ℝ) : Decays (blot ι K) :=
  (tarnish_decay _ _).add ((mesh_decay.add (ticks 2 (by decide) (by intro; omega))).const_mul _)

variable {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
  {s : Finset (Wall ι)} {p : Equiv.Perm (box ι n)} {K : ℝ}

open Pool.Comb

theorem Tracks.regular_cost (hp : Tracks K s g f p) :
    MostlyGrid (blot ι K n) (regular s f p K (tick ((n/2 : ℕ) : ℤ))) := by
  have pos := tick_pos (n : ℤ)
  apply (hp.landing.and (edge_most s hp.walls
    (div_nonneg (tick_pos _).le pos.le))).mono
  rintro x ⟨a,b⟩
  refine ⟨a, fun z hz => ?_⟩
  let y := (tick (n : ℤ))⁻¹ • z
  have back : tick (n : ℤ) • y = z := smul_inv_smul₀ pos.ne' z
  have close : dist x.site y ≤ tick ((n/2 : ℕ) : ℤ) / tick (n : ℤ) := by
    rw [xy_eq, ← tick_nat, ← back, dist_smul₀, Real.norm_of_nonneg pos.le] at hz
    exact (le_div_iff₀' pos).mpr hz
  exact ⟨b (Metric.mem_closedBall'.mpr close), samePiece_of_ball b close⟩

def Stroke (g : Matrix ι ι ℝ) (f : (ι → ℝ) → ι → ℝ)
    (p : Equiv.Perm (box ι n)) (K : ℝ) (x : box ι n) (z : ι → ℝ) :=
  dist ((p x).xy - g.mulVec (x.xy - z)) (physical n f z) ≤ K * tick (-(n : ℤ))

theorem Tracks.stroke (hp : Tracks K s g f p)
    {x : box ι n} {z : ι → ℝ} (good : fitsAt s f p K x) (same : shares s x z) :
    Stroke g f p K x z := by
  have pos := tick_pos (n : ℤ)
  let y := (tick (n : ℤ))⁻¹ • z
  have back : tick (n : ℤ) • y = z := smul_inv_smul₀ pos.ne' z
  obtain ⟨o,h⟩ := good
  have aff := hp.affine _ o y same.1 same.2
  unfold Stroke
  rw [xy_eq, xy_eq, ← tick_nat]
  have mv : g.mulVec (tick (n : ℤ) • x.site - z) =
      tick (n : ℤ) • (f x.site - f y) := by rw [aff, ← Matrix.mulVec_smul, smul_sub, back]
  rw [mv, ← smul_sub, physical, dist_smul₀, Real.norm_of_nonneg pos.le]
  rw [show (tick (n : ℤ))⁻¹ • z = y from rfl, dist_eq_norm, sub_sub, sub_add_cancel,
    ← dist_eq_norm, ← mesh_tick, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h pos.le

theorem Tracks.spots (hp : Tracks K s g f p) :
    MostlyGrid (blot ι K n) (spot g f p K) :=
  hp.regular_cost.mono fun _ hx z h => hp.stroke hx.1 (hx.2 z h)

theorem heads_near {B : DigitBand ι} {x y : Labels B} {k : ℤ} (e : head k x = head k y) :
    dist x.xy y.xy ≤ tick k :=
  (dist_pi_le_iff (tick_pos _).le).mpr fun i => head_xy (congrFun e i)

lemma plus_stroke {x y : box ι n}
    (hx : Stroke g f p K x y.xy)
    (hy : Stroke g f p K y y.xy) :
    dist ((p x).xy - (p y).xy) (g.mulVec (x.xy - y.xy)) ≤
      2 * (K * tick (-(n : ℤ))) := by
  rw [Stroke, sub_self, Matrix.mulVec_zero, sub_zero] at hy
  rw [dist_eq_norm, sub_right_comm, ← dist_eq_norm, two_mul]
  exact (dist_triangle_right ..).trans (add_le_add hx hy)

/-- Local affine estimate (physical coordinates at a pair of good points). -/
theorem spot.pair {x y : box ι n}
    (hx : spot g f p K x) (hy : spot g f p K y)
    (d : dist x.xy y.xy ≤ tick ((n/2 : ℕ) : ℤ)) :
    dist ((p x).xy - (p y).xy) (g.mulVec (x.xy - y.xy)) ≤
      2 * (K * tick (-(n : ℤ))) := by
  exact plus_stroke (hx y.xy d) (hy y.xy (by rw [dist_self]; exact (tick_pos _).le))

theorem drift_quad {B : DigitBand ι} {r : ℝ} {a b c d : Labels B}
    (h : dist (a.xy - c.xy) (b.xy - d.xy) ≤ r) :
    DriftAlong r (a - b - (c - d)) := by
  intro i
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm]
  refine ⟨((a i).val - (c i).val) - ((b i).val - (d i).val), by simp, ?_⟩
  have hi := (dist_pi_le_iff (dist_nonneg.trans h)).mp h i
  rw [Real.dist_eq] at hi
  simp only [Pi.sub_apply, Labels.xy, Word.xy, ← mul_sub] at hi
  rw [abs_mul, abs_of_pos (tick_pos _)] at hi
  push_cast
  exact hi

def fog (K : ℝ) (n : ℕ) := (2*|K|) * tick (-(n : ℤ))

theorem hint [DecidableEq ι]
    (hp : Implements K (1 : Matrix ι ι ℝ) p) :
    ∃ d : box ι n → box ι n,
      (∀ x y, head ((n/2 : ℕ) : ℤ) x = head ((n/2 : ℕ) : ℤ) y → d x = d y) ∧
      MostlyGrid (blot ι K n) (fun x => DriftAlong (fog K n) (p x - x - d x)) := by
  obtain ⟨_, _, s, f, hp⟩ := hp
  let top := head (B := radial (ι := ι) n) ((n/2 : ℕ) : ℤ)
  let pick z := Classical.epsilon fun x => spot 1 f p K x ∧ top x = z
  refine ⟨fun x => p (pick (top x)) - pick (top x), ?_, hp.spots.mono ?_⟩
  · intro x y h
    simp only [show top x = top y from h]
  intro x hx
  let y := pick (top x)
  have : spot 1 f p K y ∧ top y = top x := Classical.epsilon_spec
    (show ∃ z, spot 1 f p K z ∧ top z = top x from ⟨x,hx,rfl⟩)
  have h := hx.pair this.1 (heads_near this.2.symm)
  rw [Matrix.one_mulVec, ← mul_assoc] at h
  rw [fog, abs_of_pos hp.pos]
  exact drift_quad h

end Cube

-- cf. Mesh.Rare and estimates there
theorem MostlyGrid.sectionY [Digit] {X Y : Type} [Alphabet X] [Alphabet Y]
    {p : X × Y → Prop} {ε : ℝ}
    (h : ∀ y, MostlyGrid ε (fun x => p (x,y))) : MostlyGrid ε p := by
  have h' : MostlyGrid ε (fun a : Y × X => p (a.2,a.1)) := by
    classical
    simp only [MostlyGrid, Law.prob_eq] at *
    rw [unif_prod, Law.avg_prod]
    exact Law.avg_le _ fun y _ => h y
  exact h'.equiv (Equiv.prodComm ..)

namespace ThermalShift

open Arena Hush Cube
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Equiv

variable [Digit]

def idPrice (ι : Type) [Fintype ι] (w : ℝ) (a : Bond) (K : ℝ) (n : ℕ) :=
  postage (radial (ι := ι) n) w (a.fee (n / 4)) (n / 4) (n / 2)
    (fog K n) (blot ι K n)

theorem fog_low (K : ℝ) :
    Decays fun n => fog K n / tick (-((n/4 : ℕ) : ℤ)) := by
  simp_rw [fog, mul_div_assoc]
  exact (ticks 4 (by decide) (by intro; omega)).const_mul _

theorem decay_width (ι : Type) [Finite ι] {f : ℕ → ℝ} (hf : Decays f) :
    Decays fun n => f n * width (box ι n) := by
  refine (hf.linear_mul.const_mul (2 * Nat.card ι * Real.log Digit.val)).congr ?_
  intro n
  rw [width_radial]
  ring

theorem decay_mist (ι : Type) [Finite ι] {f : ℕ → ℝ} (hf : Decays f) :
    Decays fun n => mist (f n) (width (box ι n × box ι n)) := by
  simp_rw [mist, width_prod, mul_add]
  have h := decay_width ι hf.sqrt
  exact (hf.sqrt.mul_const 2).add (h.add h)

theorem decay_idPrice (ι : Type) [Fintype ι] (w : ℝ) (a : Bond) (K : ℝ) :
    Decays (idPrice ι w a K) := by
  have pred : Decays (fun n => hail ι (tick ((n/4 : ℕ) : ℤ) / tick ((n/2 : ℕ) : ℤ))) :=
    (ticks 4 (by decide) (by intro; omega)).hail _
  have high : Decays (fun n => fog K n / tick ((n/4 : ℕ) : ℤ)) := by
    simp_rw [fog, mul_div_assoc]
    exact (ticks 4 (by decide) (by intro; omega)).const_mul _
  have motion := (((fog_low K).hail ι).add (high.hail ι)).add (decay_mist ι (blot_decay ι K))
  have p := (a.decay_fee.div 4 (by decide)).const_mul 2
  exact (p.add (pred.sqrt.const_mul _)).add (p.add ((pred.add motion).sqrt.const_mul _))

theorem idPrice_joint [Arena.Facts] [AmbientSpace.AmbientFacts] [StateSpace.CoreFacts]
    {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
    {w K : ℝ} (hw : t.width ≤ w)
    {a : Bond} {x : StateSpace A t ι} {S : ℝ} (hx : x.Close a S)
    {n : ℕ} (hm : a.Ready S (n/4)) (hr : fog K n ≤ tick (-((n/4 : ℕ) : ℤ)))
    {Y : Type} [Alphabet Y] (p : Y → Perm (box ι n)) (hp : ∀ y, Implements K 1 (p y))
    (q : Perm (box ι n × Y)) (hq : ∀ z, q z = (p z.2 z.1,z.2)) :
    toll (x.rho n ⊠ A.anchor Y t.u) q ≤ idPrice ι w a K n := by
  choose d know good using fun y => hint (hp y)
  let offset (a : box ι n × Y) := d a.2 a.1
  let ok (a) := DriftAlong (fog K n) ((q a).1 - a.1 - offset a)
  have high : MostlyGrid (blot ι K n) ok := by
    apply MostlyGrid.sectionY
    intro y
    simp only [ok, hq]
    exact good y
  have r := radial_mono (ι := ι) (show n / 4 ≤ n by omega)
  refine forecast r hw (StateSpace.caps_restrict _ x).upper (parcel_center r hx hm)
    (by omega) ?_ hr q (fun z => by rw [hq])
    offset ?_ (fun a => ¬ ok a) high (fun _ h => not_not.mp h)
  · exact mul_nonneg (by positivity) (tick_pos _).le
  · rintro ⟨a,x⟩ ⟨b,y⟩ rfl; exact know x a b

end ThermalShift

open ThermalShift Arena Hush Equiv Cube
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

theorem StateSpace.IdentityLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts]
    [StateSpace.CoreFacts] : StateSpace.IdentityLaw where
  identity_rate := by
    intro _ ι _ _ w a K
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((fog_low K).clear zero_lt_one)
    apply Eventually.exists (f:=atTop)
    filter_upwards [(decay_idPrice ι w a K).major, a.wait 4 (by decide), long N]
      with b hb late warm A _ _ t hw S x hx n hn
    have r : fog K n ≤ tick (-((n/4 : ℕ) : ℤ)) :=
      (div_le_one (tick_pos _)).mp (hN n (warm.trans hn.waited))
    constructor
    · intro p hp
      have joint := idPrice_joint hw hx (late hn) r (fun _ : Unit => p) (fun _ => hp)
        (p.prodCongr (.refl _)) (fun _ => rfl)
      rw [toll_pad] at joint
      exact joint.trans (hb n)
    · intro Y _ p hp q hq
      let e := prodComm Y (box ι n)
      let q' := e.symm.trans (q.trans e)
      change toll _ q ≤ _
      rw [toll_via (h := q') (run_swap ..) (fun z => by simp [q',e])]
      exact (idPrice_joint hw hx (late hn) r p hp q'
        (fun z => by simp [q',e,hq])).trans (hb n)

/-- Also allow arbitrarily bad estimates for a bounded number of terms.
Cf. `FullBand.Verify.patch` (eventual sufficient for `Decays`), not
importing it for the same reason as `FullBand.Verify.limit` above. -/
theorem Bond.cover_head (d : ℕ) (f : ℕ → ℝ) :
    ∀ᶠ b : Bond in atTop, ∀ i < d, f i ≤ b.fee i := by
  change ∀ᶠ b : Bond in atTop, ∀ i ∈ Set.Iio d, f i ≤ b.fee i
  rw [eventually_all_finite (Set.finite_Iio _)]
  intro i _
  let y := Real.exp (-1 * i)
  have yp : 0 < y := Real.exp_pos _
  let c : Bond := ⟨0, |f i| / y, 1, by positivity, by norm_num⟩
  filter_upwards [eventually_ge_atTop c] with b h
  refine (le_abs_self _).trans (le_trans ?_ (h.2 i))
  exact (div_mul_cancel₀ _ yp.ne').symm.le

theorem IdentityClaim.of_prerequisites [StateSpace.IdentityLaw] : IdentityClaim := by
  intro _ ι _ _
  constructor
  · intro w K a
    obtain ⟨b,h⟩ := StateSpace.identity_rate (ι := ι) w a K
    refine ⟨b, fun _ _ _ _ hw S x hx n hn => ?_⟩
    obtain ⟨u,v⟩ := h hw hx hn
    exact ⟨u, fun _ _ p g => v p g _ (fun _ _ => rfl)⟩
  · intro K A _ _ t x hx
    obtain ⟨a, hx⟩ := hx
    obtain ⟨b,h⟩ := StateSpace.identity_rate (ι := ι) t.width a K
    let δ (i) := dist (x.rho i) (A.anchor _ t.u)
    apply Eventually.exists (f:=atTop)
    filter_upwards [cover_head b.delay (fun i => 2 * δ i + 0), eventually_ge_atTop b] with
      c head tail n
    by_cases hn : n < b.delay
    · have bound {Ω : Type} [Alphabet Ω] {y : A Ω}
          (hy : dist y (A.anchor _ t.u) ≤ δ n) (p : Perm Ω) : toll y p ≤ c.fee n :=
        le_trans (toll_approx hy (by rw [toll, run_anchor, dist_self])) (head n hn)
      exact ⟨fun _ _ => bound le_rfl _,
        fun _ _ _ _ => bound (by rw [anchor_prod, dist_pack_left]) _⟩
    · obtain ⟨u,v⟩ := h (t := t) le_rfl hx (ready_one.mpr (not_lt.mp hn))
      exact ⟨fun p g => (u p g).trans (tail.2 n),
        fun _ _ p g => (v p g _ (fun _ _ => rfl)).trans (tail.2 n)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
