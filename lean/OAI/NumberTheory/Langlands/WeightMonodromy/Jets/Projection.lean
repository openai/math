module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Entry

/-!
# Port projection and pressure

When a projected emitter retains rank, identify it as the unique
minimum of literal tests. Every test emits it by passing to the
ultralimit; for the test in the other direction promote and use
metric saturation here. Apply to ramps, with the trimmed rank
computed from the ramp law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open NumberField EN Thick Filter Topology

variable {G : Geo kit} {gs : ℕ → Geo finiteKit}
    [Mixer] [Control G] [Split G] [Gauge G]
    [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {K : GField} {p : Nat.Primes} {D : ℝ}
    {L : GeoLimit gs G}

namespace Bolt

variable {P : Bolt gs K}

/-- A test of the literal. -/
def Lamp (P : Bolt gs K) (L : GeoLimit gs G) (p : Nat.Primes) (D : ℝ)
    (q : State G (tile K p D).label.lab) : Prop :=
  ∃ qs, L.Rep qs q ∧
    ∀ᶠ j in U.f, LowAll (qs j) 0 ∧ (P j).Reads (qs j) (literal K p D j)

lemma Safe.emit (h : P.Safe) {q} (hq : P.Lamp L p D q) :
    Emits _ q (P.out L p D).state := by
  let c := (tile K p D).rep.addCursor
  obtain ⟨b,r⟩ := h
  obtain ⟨qs,hr,h⟩ := hq
  have hx : L.RepAt c.cursor qs q := hr
  have low : LowAll q 0 := by
    refine Low.all (B := (tile K p D).label) ?_
    refine hx.low c _ (fun _ => .id _) (fun _ => rfl) (temp.tendsto_T 0) ?_
    exact h.mono fun _ x => by rw [zero_mul]; exact x.1 _ _
  obtain ⟨f,hf,e⟩ := models_residue K p D b
  erw [r.out, ← e, send_dual]
  apply (Feed.emit_val_iff _ _ _ low).mpr
  refine hx.emit b.rep.addCursor (r.rep L).state f.toMap
    (fun j => ⟨fun x => b.red j (literal K p D j x), trivial⟩) hf ?_
  exact (r.fits.and h).mono fun _ x => (x.1.rep.reads_iff x.2.1).mp x.2.2

lemma Full.lamp [∀ j, MT.FiniteAPI (gs j)] (h : P.Full L p D) :
    P.Lamp L p D (P.out L p D).state := by
  obtain ⟨b,r⟩ := h.safe
  let c := (tile K p D).rep.addCursor
  let f (j) (x : (c.seq j)) := b.red j (literal K p D j x)
  let qs (j) : State (gs j) (c.seq j).lab := MT.promote (P.view b j) 0 (f j)
  have low j : LowAll (0 : State (gs j) (c.seq j).lab) 0 :=
    anchor_zero .. ▸ Feed.anchor_low 0
  have test : ∀ᶠ j in U.f, LowAll (qs j) 0 ∧ (P j).Reads (qs j) (literal K p D j) := by
    refine r.fits.mono fun j k => ?_
    have l : LowAll (qs j) 0 := (MT.promote_improves _ _ _).low (low j)
    exact ⟨l, (k.rep.reads_iff l).mpr (MT.promote_sees (P.view b j) (low j) (f j))⟩
  have le : ∀ᶠ j in U.f, dist (qs j) 0 / temp.D j ≤ dist (P.view b j) 0 / temp.D j := by
    refine Eventually.of_forall fun j =>
      div_le_div_of_nonneg_right (MT.promote_upgrade_move _ ?_) (temp.D_pos j).le
    rw [← Em.c_zero]
    exact low j (b.seq j) ⟨f j,trivial⟩
  have k := (r.rep L).dist (L.em_zero _)
  obtain ⟨q,hq⟩ := L.exists_lim_of_le (L.zeroAt c.cursor) k le
  have x : P.Lamp L p D q := ⟨qs,hq,test⟩
  have eq : q = (P.out L p D).state := by
    refine Feed.saturated (h.safe.nonneg ..) (h.safe.emit x) ?_
    rw [tendsto_nhds_unique h.sq (r.sq L)]
    exact pow_le_pow_left₀ dist_nonneg
      (le_of_tendsto_of_tendsto (hq.dist (L.zeroAt _)) k le) _
  exact eq ▸ x

end Bolt

open Slots Analysis.Langlands.Square Finset

private def triangle (t u : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, max (slope n t i - u) 0

set_option linter.unusedSectionVars false
private lemma clip_err {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    |2*d*max x 0 - (max x 0 ^ 2 - max (x-d) 0 ^ 2)| ≤ d^2 := by
  rcases le_total x 0 with h|h
  · simp [max_eq_right h, max_eq_right (by linarith : x-d ≤ 0), sq_nonneg]
  rw [max_eq_left h]
  rcases le_total (x-d) 0 with e|e
  · rw [max_eq_right e, abs_le]
    constructor <;> nlinarith
  · rw [max_eq_left e, abs_le]
    constructor <;> nlinarith

private lemma triangle_err {t u} (ht : 0 < t) (hu : 0 ≤ u) (le : u ≤ t)
    (n : ℕ) (hn : 0 < n) :
    |triangle t u n - n * ((t-u)^2 / (2*t))| ≤ t/2 := by
  have : 0 < (n:ℝ) := by positivity
  let f (i) := max (slope n t i - u) 0 ^ 2
  have z : f 0 = (t-u)^2 := by dsimp only [f]; rw [slope_zero hn.ne',max_eq_left (by linarith)]
  have e : f n = 0 := by simp [f,Slots.slope,hu]
  have p : 0 < 2*(t/n) := by positivity
  apply le_of_mul_le_mul_left _ p
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, mul_sub,
    show 2*(t/n)*(n*((t-u)^2/(2*t))) = (t-u)^2 by field_simp]
  rw [← z, ← sub_zero (f 0), ← e, ← sum_range_sub' f n, triangle, mul_sum,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [show 2*(t/n)*(t/2) = (n:ℝ) * (t/n)^2 by field_simp]
  simpa only [card_range, nsmul_eq_mul] using
    (sum_le_card_nsmul (range n) (fun i => |2*(t/n)* max (slope n t i-u) 0 - (f i - f (i+1))|)
      ((t/n)^2) (by
        intro i hi
        have k := mem_range.mp hi
        have step : slope n t (i+1)-u = slope n t i-u-t/n := by
          rw [Slots.slope,Slots.slope,Nat.cast_sub k,Nat.cast_sub k.le,Nat.cast_succ]; ring
        dsimp only [f]
        rw [step]
        exact clip_err (by positivity) _))

private lemma triangle_lim {w t u} (hw : 0 < w) (ht : 0 < t) (hu : 0 ≤ u) (le : u ≤ t) :
    Tendsto (fun j => triangle t u (steps w j) / N j) U.f (𝓝 (w * ((t-u)^2 / (2*t)))) := by
  refine ((tendsto_steps hw.le).mul_const _).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_const_nhds.div_atTop tendsto_N (a := t/2))
  filter_upwards [(tendsto_steps_atTop hw).eventually (eventually_gt_atTop 0)] with j hj
  rw [div_mul_eq_mul_div, dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (N_pos j)]
  exact div_le_div_of_nonneg_right (triangle_err ht hu le _ hj) (N_pos j).le


/-- Bolt for a ramp. -/
def ribbon (S : ∀ j, Slots (gs j) K) (J : Band K.G) (w t : ℝ) : Bolt gs K :=
  fun j => (S j).ramp J Set.univ (steps w j) (t * N j)

variable {S : ∀ j, Slots (gs j) K}
    {q : ℕ} [Fact q.Prime] {σ : K →+* Cp q}
    (g : ∀ᶠ j in U.f, (S j).Geometry σ)
    {J : Band K.G} {w t u : ℝ}

include g

lemma ribbon_bound (ht : 0 ≤ t) : (ribbon S J w t).Bound t :=
  g.mono fun j G => G.ramp_bound _ _ _ (mul_nonneg ht (N_pos j).le)

lemma ribbon_drop (hw : 0 < w) (ht : 0 < t) (hu : 0 ≤ u) (le : u ≤ t) :
    ((ribbon S J w t).drop u).mass = J.mass * (w * ((t-u)^2 / (2*t))) := by
  refine Tendsto.limUnder_eq (((triangle_lim hw ht hu le).const_mul J.mass).congr' (g.mono fun j G => ?_))
  have p := N_pos j
  let n := steps w j
  have a : Antitone (fun i => slope n (t * N j) i - u*N j) :=
    fun _ _ k => sub_le_sub (slope_anti _ (by positivity) k) le_rfl
  simp only [Bolt.drop,ribbon]
  rw [ramp,G.step_drop _ _ _ _ (mul_nonneg hu p.le),
    G.step_len _ _ _ (a.antitoneOn _)]
  have e (i) : max (slope n (t * N j) i - u * N j) 0 =
      max (slope n t i-u) 0 * N j := by
    rw [max_mul_of_nonneg _ _ p.le, zero_mul, sub_mul]
    unfold Slots.slope; ring_nf
  simp_rw [e]
  rw [← sum_mul, show ω.real Set.univ = 1 by simp, one_mul,triangle]
  dsimp only [n]
  field_simp

lemma ribbon_candidate [∀ j, MT.FiniteAPI (gs j)]
    (hw : 0 < w) (ht : 0 < t)
    (fit : (ribbon S J w t).Full L p D) :
    Candidate L S p D J w t ((ribbon S J w t).out L p D) where
  tests := fit.lamp
  emit := fit.safe.emit
  low := fit.safe.nonneg ..
  high := fit.safe.bound L p D (ribbon_bound g ht.le)
  trim hu le := by
    have z := fit.trim (u := 0) le_rfl
    rw [Em.c_zero, inf_eq_right.mpr (fit.safe.nonneg ..), Em.rk_zero] at z
    rw [fit.trim hu, sub_eq_zero.mp z.symm,
        ribbon_drop g hw ht le_rfl ht.le, ribbon_drop g hw ht hu le]
    field_simp; ring

lemma ribbon_box : ∀ᶠ j in U.f,
    ribbon S J w t j ≤ (S j).box J Set.univ (steps w j) (t * N j) := by
  refine g.mono fun j G => ?_
  rcases le_total 0 (t * N j) with h|h
  · exact G.ramp_le_box _ _ _ h
  · refine step_le_iff.mpr fun i _ => ?_
    rw [Slots.slope,G.box_cold _ _ _ (mul_nonpos_of_nonpos_of_nonneg h (by positivity))]
    exact bot_le

attribute [local instance] Echo.sound

lemma box_ribbon (hu : 0 ≤ u) (le : u ≤ 1) : ∀ᶠ j in U.f,
    (S j).box J Set.univ (steps (u*w) j) ((1-u)*t*N j) ≤ ribbon S J w t j := by
  refine g.mono fun j G => ?_
  rcases le_total w 0 with h|h
  · rw [steps_eq_zero (mul_nonpos_of_nonneg_of_nonpos hu h), G.box_order_zero]
    exact bot_le
  have k := steps_mono (mul_le_of_le_one_left h le) j
  cases e : steps (u*w) j with
  | zero => rw [G.box_order_zero]; exact bot_le
  | succ i =>
    rw [e] at k
    refine le_trans ?_ (le_step k)
    refine G.box_mono le_rfl .rfl le_rfl ?_
    rw [mul_assoc,mul_comm (1-u)]
    rcases le_total (t * N j) 0 with l|l
    · exact le_max_of_le_right (mul_nonpos_of_nonpos_of_nonneg l (by linarith))
    refine le_max_of_le_left (mul_le_mul_of_nonneg_left ?_ l)
    rw [le_div_iff₀ (by exact_mod_cast Nat.succ_pos i |>.trans_le k),
      Nat.cast_sub (le_of_lt (show i < _ from k))]
    have s := steps_le (mul_nonneg hu h) j
    rw [e] at s
    push_cast at s
    nlinarith [lt_steps_add_one w j]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN Thick Filter

variable {q : ℕ} [Fact q.Prime] {g : Geo finiteKit} {m : MT.Mode} {K : GField}

lemma Built.rate {d : Jets g q} (h : Built m d) (A) : g.rate A = logCard A := by
  cases h with
  | @mk B _ O _ => exact MT.Bank.OK.physical A

lemma gauge {gs : ℕ → Geo finiteKit} {G : Geo kit}
    (L : GeoLimit gs G) {d : ∀ j, Jets (gs j) q}
    (h : ∀ᶠ j in U.f, Built m (d j)) : Gauge G where
  rate_eq A := tendsto_nhds_unique (L.rate A)
    ((scale.tendsto_rate A).congr' (h.mono fun _ k => congrArg₂ _ (k.rate _).symm rfl))

lemma Built.geometry [Entry] {d : Jets g q} (h : Built m d) (σ : K →+* Cp q) :
    (d.slots K σ).Geometry σ := by
  cases h with
  | mk O => exact ((Entry.physical O).active K σ).toGeometry

lemma Built.fitsAll [Entry] {d : Jets g q} (h : Built .zoom d) (σ : K →+* Cp q) :
    (d.slots K σ).FitsAll q := by
  cases h with
  | mk O => exact (Entry.physical O).fitsAll K σ rfl

/-- Finite and limiting emitter infrastructure. -/
class EngineRoom : Prop extends Mixer, Entry where
  finite (g : Geo finiteKit) [Control g] [Split g] : MT.FiniteAPI g

attribute [local instance] EngineRoom.finite Echo.sound

/-- For zoom slots a short ramp fits the tile directly. -/
theorem zoom [EngineRoom] : Closeup where
  short _ {gs} _ _ {G} _ _ L {a} _ d h K σ D J w t hw ht hs le := by
    have := gauge L h
    have g := h.mono fun _ k => k.geometry σ
    refine ⟨_, ribbon_candidate g hw ht ?_⟩
    have r : (ribbon (series d K σ) J w t).On (tile K a D) := by
      refine ⟨h.mono (fun j k => ?_), _, ribbon_bound g ht.le⟩
      have f := (k.geometry σ).ramp_fits_of_all (k.fitsAll σ)
        Set.univ (steps w j) hs (mul_nonneg ht.le (N_pos j).le)
      exact f.digit_up (steps_mono ((le_div_iff₀ (pos_log_prime a)).mpr le) j)
    exact ⟨r.isSafe, r.loss_eq_zero _ _ _ (tile_width ..).le⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
