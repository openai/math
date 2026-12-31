module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.Spool
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Certification
public import OAI.NumberTheory.Langlands.WeightMonodromy.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Digits
import OAI.NumberTheory.Langlands.EN.Emit
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Obtaining tickets from finite pressure certificates

Isolate ultralimit passage on an abstract relay family `L` with channels `S`
and limit relations `M`. We need:

* the transferred references represented by the transfers of any reps;
* `Stamps`: the pulse estimate at every finite index, up to an ultrafilter,
  with budget tending to the requested budget (allowing a little slack
  for quadratic fees);
* the references, and a zoom-prefix emitter, being the candidates of the
  jets API.

Then `ticket_of_stamps` obtains the ticket.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Pulse _root_.Filter
open scoped Topology

variable {K : GField} (p : Nat.Primes)
variable {L : ℕ → Relay Bool} (S : (j : ℕ) → Channels (L j) K)
variable {G : Option Bool → Geo kit}
  (M : (i : Option Bool) → GeoLimit (fun j => (L j).geo i) (G i))

/-- Pulse stamps for a query at prefix width W and error budget E.
Total fee weight c. -/
def Stamps (q : Query K) (c W E : ℝ) : Prop :=
  let H := q.T / c
  ∃ (hw : W ≤ q.D) (e : ℕ → ℝ) (r : ℝ), q.w ^ 2 * r + q.slack ≤ E ∧
    Tendsto e U.f (𝓝 r) ∧ ∀ᶠ j in U.f,
      Estimate (S j) p q.J (H * N j) (δ q.X (H * N j))
        (steps q.w j) (tileDepth p q.D j) (tileDepth p W j)
        (tileDepth_mono p hw j) (e j)

/-- Compatibility for transferred references. -/
def Carried {A : Lab kit}
    (y : (i : Bool) → State (G (some i)) A) (x : State (G none) A) : Prop :=
  ∀ ys : (j : ℕ) → (i : Bool) → State ((L j).geo (some i)) (family.lens.seq A j),
    (∀ i, (M (some i)).Rep (fun j => ys j i) (y i)) →
      (M none).Rep (fun j => (L j).transfer (ys j)) x

/-- The quadratic fee in limit units. -/
private lemma normalize_fee (X H : ℝ) (j : ℕ) {g : Geo finiteKit} {A} (y : State g A) :
    fee (δ X (H * N j)) y / temp.L j =
      lon y / temp.L j + δ X H * (dist y 0 / temp.D j) ^ 2 := by
  rw [fee, add_div, div_pow, ULScale.D_sq, ← ULScale.T_mul_L, δ, ← mul_assoc, mul_inv]
  change _ + ((δ X H * (N j)⁻¹) * _) / _ = _ + _ * (_ / (N j * _))
  ring

/-- Bound the limit fee of a candidate. -/
private lemma fee_candidate {q : Query K} {c : ℝ} (hX : 0 < q.X) (hw : 0 < q.w)
    (hc : 0 < c) {gs : ℕ → Geo finiteKit} {g : Geo kit} [EmCore g] {l : GeoLimit gs g}
    {ts : (j : ℕ) → Slots (gs j) K} {D} {y}
    (hy : Jets.Candidate l ts p D q.J q.w (q.T / c) y) :
    lon y.state + δ q.X (q.T / c) * dist y.state 0 ^ 2 ≤
      (q.T / c) * (q.w * q.J.mass) / 2 + q.slack / c := by
  have ht : 0 < q.T := mul_pos (mul_pos hX hw) (Real.exp_pos _)
  have hd : 0 < δ q.X (q.T / c) := inv_pos_of_pos (by positivity)
  refine add_le_add (hy.rank (div_pos ht hc)).le
    ((mul_le_mul_of_nonneg_left (hy.sq_le (div_pos ht hc)) hd.le).trans ?_)
  apply le_of_eq
  rw [δ, Query.slack, area, Query.x, Band.mass_profile, max_eq_left hw.le]
  field_simp
  ring

/-- Joint reading fee bound gives existence of limit with longitude bound. -/
private lemma fee_limit {gs : ℕ → Geo finiteKit} {g : Geo kit} (l : GeoLimit gs g)
    {X H : ℝ} (hd : 0 < δ X H) (A : Replica family)
    (ys : (j : ℕ) → State (gs j) (A.seq j).lab)
    {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f U.f (𝓝 a))
    (h : ∀ᶠ j in U.f, LowAll (ys j) 0 ∧ fee (δ X (H * N j)) (ys j) / temp.L j ≤ f j) :
    ∃ y : State g A.obj.lab, l.Rep ys y ∧ lon y ≤ a := by
  simp only [normalize_fee] at h
  have hb : ∀ᶠ j in U.f, dist (ys j) 0 / temp.D j ≤ √((a + 1) / δ X H) := by
    filter_upwards [h, hf.eventually_le_const (lt_add_one a)] with j hj hj'
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' hd]
    exact le_trans (le_add_of_nonneg_left
      (div_nonneg (hj.1 _ (.id _)).lon_nonneg (temp.L_pos _).le)) (hj.2.trans hj')
  obtain ⟨y, hy⟩ := l.exists_lim A.obj.lab (xs := ys) ⟨_, hb⟩
  exact ⟨y, hy, le_of_tendsto_of_tendsto hy.lon hf (h.mono fun j hj =>
    (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))).trans hj.2)⟩

private def shortenMap {W D : ℝ} (hw : W ≤ D) (j : ℕ) :
    Lab.Map ((tile K p D).seq j).lab ((tile K p W).seq j).lab :=
  ⟨shorten (K := K) (tileDepth_mono p hw j), trivial⟩

/-- The displacement comparison at the limit. -/
private lemma joint {W D : ℝ} (hw : W ≤ D)
    {gs : ℕ → Geo finiteKit} {g : Geo kit} {l : GeoLimit gs g}
    {x : State g (tile K p D).label.lab} {y : State g (tile K p W).label.lab}
    {xs ys} (hx : l.Rep xs x) (hy : l.Rep ys y)
    {ρ : ℕ → ℝ} (hρ : Tendsto (fun j => ρ j / temp.D j) U.f (𝓝 0))
    (h : ∀ᶠ j in U.f, ∀ z, disp ((tile K p W).seq j) (.id _) (ys j) z ≤
      2 * (ρ j + disp _ (shortenMap p hw j) (xs j) z)) :
    ∀ z, Emit _ (prefixRead K p D W).toMap x z → Emits _ y z := by
  intro z hz
  obtain ⟨zs, hzs⟩ := l.exists_rep z
  have hd := hx.disp (tile K p W).rep.addCursor hzs
    (prefixRead K p D W).toMap (shortenMap p hw)
    (prefixRead_reps (fun j => shortenMap p hw j) (fun _ _ => shorten_red ..))
  erw [disp_eq_zero.mpr hz] at hd
  have ht := (hρ.add hd).const_mul 2
  rw [add_zero, mul_zero] at ht
  refine disp_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  refine le_of_tendsto_of_tendsto (hy.disp (tile K p W).rep.addCursor hzs
    (.id _) (fun _ => .id _) (fun _ => rfl)) ht ?_
  filter_upwards [h] with j hj
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hj (zs j)) (temp.D_pos _).le

private lemma choose_states {α : ℕ → Type} [∀ j, Nonempty (α j)] {P : (j : ℕ) → α j → Prop}
    (h : ∀ᶠ j in U.f, ∃ z, P j z) : ∃ zs : ∀ j, α j, ∀ᶠ j in U.f, P j (zs j) := by
  classical
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp h
  choose! z hz using h
  exact ⟨z, eventually_iff_exists_mem.mpr ⟨s, hs, hz⟩⟩

/-- A joint bound with specified limit. -/
private lemma bound {f : Bool → ℕ → ℝ} {d : ℕ → ℝ} {a : ℝ}
    (hd : ∀ j, 0 < d j)
    (h : ∀ i, ∃ b ≤ a, Tendsto (fun j => f i j / d j) U.f (𝓝 b)) :
    ∃ g : ℕ → ℝ, (∀ j i, f i j ≤ g j) ∧ Tendsto (fun j => g j / d j) U.f (𝓝 a) := by
  choose b hb ht using h
  let g j := max (max (f false j) (f true j)) (a * d j)
  refine ⟨g, fun j i => ?_, ?_⟩
  · cases i
    · exact (le_max_left ..).trans (le_max_left ..)
    · exact (le_max_right ..).trans (le_max_left ..)
  have h := ((ht false).max (ht true)).max (tendsto_const_nhds (x := a))
  rw [max_eq_right (max_le (hb false) (hb true))] at h
  refine h.congr fun j => ?_
  simp only [g, ← max_div_div_right (hd j).le, mul_div_cancel_right₀ _ (hd j).ne']

variable {p S M}

private lemma state_of_stamps {q : Query K} {c W E : ℝ}
    [∀ i, EmCore (G (some i))]
    (hw : 0 < q.w) (hX : 0 < q.X) (hc : 0 < c) (hl : ∀ j, (L j).c = c)
    (hs : Stamps p S q c W E)
    {y : (i : Bool) → Em (G (some i)) (tile K p q.D).label}
    (hy : ∀ i, Jets.Candidate (M (some i)) (fun j => S j (some i))
      p q.D q.J q.w (q.T / c) (y i))
    {x} (hx : Carried M (fun i => (y i).state) x) :
    ∃ z, Jets.Tests (M none) (fun j => S j none) p W q.J q.w (q.T / c) z ∧
      lon z ≤ (q.T / c) * (q.w * q.J.mass) / 2 + E / c ∧
      ∀ u, Emit _ (prefixRead K p q.D W).toMap x u → Emits _ z u := by
  obtain ⟨hW, e, r, he, ht, hs⟩ := hs
  choose ys hys hread using fun i => (hy i).tests
  let H := q.T / c
  let d j := δ q.X (H * N j)
  let a := H * (q.w * q.J.mass) / 2 + q.slack / c
  have hH : 0 < H := div_pos (mul_pos (mul_pos hX hw) (Real.exp_pos _)) hc
  have hd : 0 < δ q.X H := inv_pos_of_pos (by positivity)

  -- Max fees and errors.
  obtain ⟨P, hP, hp⟩ := bound (a := a) (f := fun i j => fee (d j) (ys i j))
    temp.L_pos (fun i => by
      refine ⟨_, fee_candidate p hX hw hc (hy i), ?_⟩
      simp only [d, normalize_fee]
      exact (hys i).lon.add ((((hys i).dist ((M _).zero _)).pow 2).const_mul _))
  let A := tile K p q.D
  let B := tile K p W
  obtain ⟨ρ, hρ, hrho⟩ := bound (a := 0)
    (f := fun i j => disp (A.seq j) (.id _) (ys i j) (ys i j))
    temp.D_pos (fun i => by
      exact ⟨_, (disp_eq_zero.mpr (y i).emits).le,
        (hys i).disp A.rep.addCursor (hys i) (.id _) (fun _ => .id _) (fun _ => rfl)⟩)

  -- Joint outputs.
  let xs j := (L j).transfer (fun i => ys i j)
  let f j := P j + (steps q.w j : ℝ) ^ 2 * e j / c
  have hcand : ∀ᶠ j in U.f, ∃ z : State ((L j).geo none) (B.seq j).lab,
      LowAll z 0 ∧
        ((S j none).ramp q.J Set.univ (steps q.w j) (H * N j)).Reads z (literal K p W j) ∧
        fee (d j) z ≤ f j ∧
        ∀ u, disp (B.seq j) (.id _) z u ≤
          2 * (ρ j + disp _ (shortenMap p hW j) (xs j) u) := by
    filter_upwards [hs, eventually_all.mpr hread] with j hs hj
    specialize hs (fun i => ys i j) (P j) (ρ j)
      (fun i => (hj i).1) (fun i => (hj i).2) (hP j) (hρ j)
    rw [hl] at hs
    exact hs
  obtain ⟨zs, hz⟩ := choose_states hcand

  -- Take the limit.
  have hf : Tendsto (fun j => f j / temp.L j) U.f (𝓝 (a + q.w ^ 2 * r / c)) := by
    refine (hp.add ((((tendsto_steps hw.le).pow 2).mul ht).div_const c)).congr fun j => ?_
    rw [show temp.L j = N j * N j from rfl]
    dsimp only [f]
    ring
  obtain ⟨z, hzs, hlz⟩ := fee_limit (M none) hd B.rep zs hf (hz.mono fun j hj =>
    ⟨hj.1, div_le_div_of_nonneg_right hj.2.2.1 (temp.L_pos j).le⟩)

  refine ⟨z, ⟨zs, hzs, hz.mono fun _ hj => ⟨hj.1, hj.2.1⟩⟩, hlz.trans ?_, ?_⟩
  · dsimp only [a, H]
    rw [add_assoc, add_comm (q.slack / c), ← add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right he hc.le)
  · exact joint p hW (hx _ hys) hzs hrho (hz.mono fun _ hj => hj.2.2.2)

/-- Ramp area from a candidate. -/
lemma area_candidate {g : Geo kit} [EmCore g] {gs : ℕ → Geo finiteKit} {l : GeoLimit gs g}
    {D w H : ℝ} {J : Band K.G} {ts y}
    (hy : Jets.Candidate l ts p D J w H y)
    (hw : 0 ≤ w) (s : ℝ) (hs : 0 ≤ s) (h : s ≤ H) :
    rk (y ⊓ .c _ _ s) = area (J.profile w).mass H s := by
  rw [hy.trim hs h, area, Band.mass_profile, max_eq_left hw]
  ring

theorem ticket_of_stamps {q : Query K} {c W E : ℝ}
    [EmErrorTheorem] [Control (G none)] [Split (G none)] [∀ i, EmCore (G (some i))]
    (hw : 0 < q.w) (hX : 0 < q.X) (hc : 0 < c) (hl : ∀ j, (L j).c = c)
    (hs : Stamps p S q c W E)
    {y : (i : Bool) → Em (G (some i)) (tile K p q.D).label}
    (hy : ∀ i, Jets.Candidate (M (some i)) (fun j => S j (some i))
      p q.D q.J q.w (q.T / c) (y i))
    {x} (hx : Carried M (fun i => (y i).state) x)
    {b} (hb : Jets.Candidate (M none) (fun j => S j none) p W q.J q.w (q.T / c) b) :
    Ticket _ (prefixRead K p q.D W).toMap x q.x.mass (q.T / c) (E / c) := by
  obtain ⟨z, hz, fee, joint⟩ := state_of_stamps hw hX hc hl hs hy hx
  refine ticket_of_joint b z (hb.emit hz) joint (fun s hs h => (area_candidate hb hw.le s hs h).le) ?_
  rw [hb.rank (div_pos (mul_pos (mul_pos hX hw) (Real.exp_pos _)) hc)]
  exact fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

/-!
## Stamp budgets for pressure queries

Arithmetic for plugging the finite certification into the calibration of
pressure queries. Gives the full-width and prefix tickets.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick Pulse _root_.Filter
open scoped Topology
open Real

variable {K : GField} {p : Nat.Primes} {q : Query K}

/-- Scaled width in the finite certificate. -/
private def pulseWidth (p : Nat.Primes) (q : Query K) (W : ℝ) (j : ℕ) :=
  tileDepth p W j * log (p : ℕ) / steps q.w j

private lemma tendsto_width (hq : 0 < q.w) {W : ℝ} (hw : q.w * log (p : ℕ) ≤ W) :
    Tendsto (pulseWidth p q W) U.f (𝓝 (W / q.w)) := by
  have hp := pos_log_prime p
  have h := (tendsto_tileDepth p W).mul_const (log (p : ℕ))
  rw [div_mul_cancel₀ _ hp.ne', max_eq_left ((mul_pos hq hp).le.trans hw)] at h
  refine (h.div (tendsto_steps hq.le) hq.ne').congr fun j => ?_
  rw [Pi.div_apply, div_mul_eq_mul_div, div_div_div_cancel_right₀ (N_pos j).ne']
  rfl

variable {V : Type} {n : V → ℝ} {R : AR n} {d : Desk R}
  {Cs : (v : V) → Canvas d K p v} {v : Bool → V} {B : ℝ}

namespace Query.Ready

variable (h : q.Ready Cs v B)
include h

private lemma short_log : q.J.span ≤ log (p : ℕ) := by
  have hq : q.s - 1 / 8 < q.s := by linarith
  refine (Band.span_mono h.short).trans ?_
  rw [Band.span, Band.right_Ico hq, Band.left_Ico hq, sub_sub_cancel]
  refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast p.prop.two_le))
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma height {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in U.f, q.X * steps q.w j * q.u / 4 ≤ q.T / c * N j * c ∧
      q.T / c * N j * c ≤ 4 * q.X * steps q.w j * q.u := by
  have he : Tendsto (fun j => q.X * steps q.w j * q.u / N j) U.f (𝓝 q.T) := by
    simp_rw [mul_right_comm _ _ q.u, mul_div_assoc]
    rw [Query.T, mul_right_comm _ q.w]
    exact (tendsto_steps h.pos.le).const_mul _
  filter_upwards [he.eventually (Ioo_mem_nhds (show q.T / 4 < q.T by linarith [h.T_pos])
    (show q.T < q.T * 4 by linarith [h.T_pos]))] with j hj
  rw [lt_div_iff₀ (N_pos j), div_lt_iff₀ (N_pos j)] at hj
  rw [mul_right_comm _ _ c, div_mul_cancel₀ _ hc.ne']
  constructor <;> linarith only [hj]

variable {c C : ℝ} {L : ℕ → Relay Bool} {S : (j : ℕ) → Channels (L j) K}

private lemma stamps (hc : 0 < c) (hC : 0 ≤ C) (hw : q.w * log (p : ℕ) ≤ q.D)
    (hl : ∀ j, (L j).c = c) {many : Prop} (hmany : v true = v false → many)
    (hs : ∀ᶠ j in U.f, Certified C q.X (S j) p many (steps q.w j)) :
    Stamps p S q c q.D (q.full C) ∧
      ∀ W, q.Margin C (log (p : ℕ)) W → Stamps p S q c W q.fine := by
  let H j := q.T / c * N j
  let est (j : ℕ) (r : ℕ) (hr : r ≤ tileDepth p q.D j) :=
    Estimate (S j) p q.J (H j) (δ q.X (H j)) (steps q.w j) _ r hr
  let f (b : ℝ) := b * q.J.cost + C * K.d * q.u * (q.v + log q.X ^ 8)
  let g (b : ℝ) := b * q.J.cost + K.d * q.u / q.X ^ 2
  have hb := tendsto_width h.pos hw
  have hest : ∀ᶠ j in U.f,
      est j _ le_rfl (f (pulseWidth p q q.D j)) ∧
      ∀ W (hle : W ≤ q.D), q.w * log (p : ℕ) ≤ W →
        pulseWidth p q W j + C * q.v ≤ pulseWidth p q q.D j →
        est j _ (tileDepth_mono p hle j) (g (pulseWidth p q W j + C * q.v)) := by
    have hk {W} (he : q.w * log (p : ℕ) ≤ W) := steps_mono ((le_div_iff₀ (pos_log_prime p)).mpr he)
    filter_upwards [hs, hb.eventually_le_const h.width, h.height hc] with j hj hb' hh
    rw [← hl j] at hh -- rewrites q.T/c too, adjust
    have Hh : q.T / (L j).c * N j = H j := by rw [hl]
    rw [Hh] at hh
    obtain ⟨h₁, h₂⟩ := hj q.J q.s q.M (H j) (tileDepth p q.D j)
      h.short h.pieces (h.one.imp_left hmany) h.count h.budget (hk hw j) hb' hh.1 hh.2
    exact ⟨h₁, fun W hle he => h₂ _ _ (hk he j)⟩
  constructor
  · exact ⟨le_rfl, fun j => f (pulseWidth p q q.D j), f (q.D / q.w), le_rfl,
      (hb.mul_const _).add_const _, hest.mono fun _ hj => hj.1⟩
  intro W hm
  have hz := (tendsto_width h.pos hm.wide).add_const (C * q.v)
  have he : W / q.w + C * q.v < q.D / q.w := by
    rw [lt_div_iff₀ h.pos, add_mul, div_mul_cancel₀ _ h.pos.ne', mul_right_comm]
    exact hm.space
  have hle := (h.lt_of_margin hC hm).le
  refine ⟨hle, fun j => g (pulseWidth p q W j + C * q.v), g (W / q.w + C * q.v), ?_,
    (hz.mul_const _).add_const _, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right he.le q.J.cost_nonneg) le_rfl) (sq_nonneg _)) le_rfl
  · filter_upwards [hest, hz.eventually_lt hb he] with j hj he
    exact hj.2 W hle hm.wide he.le

/-- Full-width and prefix tickets. -/
lemma tickets [EmErrorTheorem] {G : Option Bool → Geo kit}
    [Control (G none)] [Split (G none)] [∀ i, EmCore (G (some i))]
    {M : (i : Option Bool) → GeoLimit (fun j => (L j).geo i) (G i)}
    (hc : 0 < c) (hC : 0 ≤ C) (hp : (Cs (v false)).phase.L = log (p : ℕ))
    (hl : ∀ j, (L j).c = c) {many : Prop} (hmany : v true = v false → many)
    (hs : ∀ᶠ j in U.f, Certified C q.X (S j) p many (steps q.w j))
    {y : (i : Bool) → Em (G (some i)) (tile K p q.D).label}
    (hy : ∀ i, Jets.Candidate (M (some i)) (fun j => S j (some i))
      p q.D q.J q.w (q.T / c) (y i))
    {x} (hx : Carried M (fun i => (y i).state) x)
    (hz : Jets.ShortTests (M none) (fun j => S j none) p) :
    Ticket _ (prefixRead K p q.D q.D).toMap x q.x.mass (q.T / c) (q.full C / c) ∧
      ∀ W, q.Margin C (Cs (v false)).phase.L W →
        Ticket _ (prefixRead K p q.D W).toMap x q.x.mass (q.T / c) (q.fine / c) := by
  have hw := h.wide false
  rw [hp] at hw ⊢
  have go {W E} (wb : q.w * log (p : ℕ) ≤ W) (hs' : Stamps p S q c W E) :
      Ticket _ (prefixRead K p q.D W).toMap x q.x.mass (q.T / c) (E / c) := by
    obtain ⟨_, hb⟩ := hz W q.J q.w (q.T / c) h.pos (div_pos h.T_pos hc) h.short_log wb
    exact ticket_of_stamps h.pos h.X_pos hc hl hs' hy hx hb
  have hs' := h.stamps hc hC hw hl hmany hs
  exact ⟨go hw hs'.1, fun W hm => go hm.wide (hs'.2 W hm)⟩

end Query.Ready
end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
