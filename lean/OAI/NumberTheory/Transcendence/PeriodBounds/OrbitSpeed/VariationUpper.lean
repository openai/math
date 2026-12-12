module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PairMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.LineSpeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FirstVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SquaredSpeed


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology Matrix.Norms.Frobenius ENNReal Cabin

/-- Skew axis. `cross` is Hermitian axis. -/
def spin := l 1 (-1) 1

/-- A combination of the axes. -/
def swing (r s : ℝ) := r • cross + s • spin

lemma spin_skew : star spin = -spin := by
  simpa [spin] using err_skew 1 (-1) 1

lemma swing_l (r s : ℝ) : swing r s = l (r+s) (r-s) 1 := by
  rw [swing,spin, ← cross_axis]
  ext (_|_) (_|_) : 2 <;> simp [l, sub_eq_add_neg]

variable [Digit] {A : Arena} {T : Therm}

local notation "N" => ComplexState A T Unit

def contrast (P : PairGauge) (full : Bool) (a b : N) :=
  if full then P.X a b - P.Y a b else bare a b

def pace (a b : N) (v : Two) := (streak (pair a b) v).toReal

def psq (a b : N) (v : Two) := pace a b v ^ 2

def hub (a b : N) := chord a b halfTime

def slack (a b : N) := 2 * psq a b cross - psq (hub a b) (hub a b) cross

lemma pace_nn (a b : N) (v : Two) : 0 ≤ pace a b v := ENNReal.toReal_nonneg

lemma walkI (a b : N) (t : unitInterval) : walk a b t = chord a b t := by
  simp [walk]

variable [A.FlagInterpolation] [A.Fold] [A.Spry] [Cabin]
variable {a b c d : ComplexState A T Unit} {D : Dial Two} {P : PairGauge}

lemma Edge.line_finite (h : Edge a b) (v : Two) : streak (pair a b) v ≠ ⊤ := by
  obtain ⟨C,o⟩ := h.2.2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (((line_results.exp _ _).mp o).2 v)

lemma Edge.pace_real (h : Edge a b) (v : Two) :
    ENNReal.ofReal (pace a b v) = streak (pair a b) v :=
  ENNReal.ofReal_toReal (h.line_finite v)

lemma Edge.exp_le (h : Edge a b) (v : Two) (u : ℝ) :
    sway (pair a b) (exp (u • v)) ^ 2 ≤ u^2 * psq a b v := by
  have f := (streak_bound (pace_nn ..)).mp (h.pace_real v).ge
  rw [← sq_abs u,psq, ← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (f u) _

lemma Edge.read_sq (h : Edge a b) {B} (f : Formula general glCoord (pair a b) B D)
    (v : Two) : psq a b v = D.p v v := by
  obtain ⟨_,p,k,_,e⟩ := squaredSpeed (D.nonneg _) (f.read_exp v)
  have u := (h.pace_real v).trans (e _ (streak_velocity _ v))
  rw [psq, (ENNReal.ofReal_eq_ofReal_iff (pace_nn ..) p).mp u, k]

lemma Gem.read_sq (g : Gem a b D) (v : Two) : psq a b v = D.p v v :=
  g.edge.read_sq g.reading v

lemma Edge.convex_pace (h : Edge a b) (k : Edge c d) (v : Two) (t : unitInterval) :
    pace (chord a c t) (chord b d t) v ≤ (1-t) * pace a b v + t * pace c d v := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (unitInterval.one_minus_nonneg t) (pace_nn ..)) (mul_nonneg t.2.1 (pace_nn ..))),
    ENNReal.ofReal_add (mul_nonneg (unitInterval.one_minus_nonneg t) (pace_nn ..))
      (mul_nonneg t.2.1 (pace_nn ..)),
    ENNReal.ofReal_mul (unitInterval.one_minus_nonneg t), ENNReal.ofReal_mul t.2.1,
    (domains.edge.convex h k t).pace_real, h.pace_real, k.pace_real, ← pair_chord]
  exact streak_convex ..

lemma Edge.spin_zero (h : Edge c c) : pace c c spin = 0 := by
  obtain ⟨_,g⟩ := h.gem
  exact sq_eq_zero_iff.mp ((g.read_sq _).trans (g.skew spin_skew))

lemma Edge.spin_le (h : Edge a b) (k : Edge c c) (t : unitInterval) :
    psq (chord c a t) (chord c b t) spin ≤ (t:ℝ)^2 * psq a b spin := by
  have f := k.convex_pace h spin t
  rw [k.spin_zero, mul_zero, zero_add] at f
  rw [psq,psq, ← mul_pow]
  exact pow_le_pow_left₀ (pace_nn ..) f _

omit [A.Spry] in
lemma Edge.center (h : Edge a b) : Edge (hub a b) (hub a b) := by
  have f := domains.edge.convex h (domains.edge.rev h) halfTime
  rwa [chord_halfTime_symm b a] at f

lemma psq_limit {α : Type*} {F : Filter α} {x y : α → N}
    (h : Edge a b) (v : Two)
    (hx : Tendsto x F (𝓝 a)) (hy : Tendsto y F (𝓝 b)) (edge : ∀ᶠ t in F, Edge (x t) (y t))
    {g : α → ℝ} (hi : Tendsto g F (𝓝 (pace a b v)))
    (upper : ∀ᶠ t in F, pace (x t) (y t) v ≤ g t) :
    Tendsto (fun t => psq (x t) (y t) v) F (𝓝 (psq a b v)) := by
  refine Tendsto.pow (tendsto_order.mpr ⟨?_, fun r hr =>
    (upper.and (hi.eventually_lt_const hr)).mono (fun _ ⟨p,q⟩ => p.trans_lt q)⟩) _
  intro r hr
  rcases lt_or_ge r 0 with hr'|hr'
  · exact .of_forall fun _ => hr'.trans_le (pace_nn ..)
  have e {a b : N} (k : Edge a b) : (pair a b) ∈ {z | streak z v ≤ ENNReal.ofReal r}ᶜ ↔
      r < pace a b v := by
    rw [Set.mem_compl_iff, Set.mem_ofPred, ← k.pace_real, ENNReal.ofReal_le_ofReal_iff hr',not_le]
  have t := (domains.embedding.continuous.tendsto (a,b)).comp (hx.prodMk_nhds hy)
  have m := t ((line_results.closed v _).isOpen_compl.mem_nhds ((e h).mpr hr))
  filter_upwards [edge,m] with z hz hm using (e hz).mp hm

open SurfaceEnergy
variable [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]

lemma Edge.pace_rev (h : Edge a b) : pace b a cross = pace a b cross := by
  rw [← sq_eq_sq₀ (pace_nn ..) (pace_nn ..)]
  obtain ⟨_,g⟩ := h.gem
  obtain ⟨_,g'⟩ := (domains.edge.rev h).gem
  rw [← psq, ← psq, g.read_sq,g'.read_sq]
  exact g.reading.square_wire g'.reading tariff vet_cross (Tape.cross_pair a b) rfl

lemma Edge.pace_hub (h : Edge a b) : pace (hub a b) (hub a b) cross ≤ pace a b cross := by
  have f := h.convex_pace (domains.edge.rev h) cross halfTime
  rwa [chord_halfTime_symm b a, h.pace_rev, ← add_mul, sub_add_cancel, one_mul] at f

lemma Edge.slack_lim (h : Edge a b) (k : Edge c c) :
    Tendsto (fun t => slack (chord c a t) (chord c b t)) (𝓝 0) (𝓝 (psq c c cross)) := by
  have ct (x : N) : Continuous (chord c x) :=
    continuous_chord continuous_const continuous_const continuous_id'
  have l (x : N) : Tendsto (chord c x) (𝓝 0) (𝓝 c) := by simpa using (ct x).tendsto 0
  have l' : Tendsto (fun t => hub (chord c a t) (chord c b t)) (𝓝 0) (𝓝 c) := by
    simpa [hub] using
      (continuous_chord (ct a) (ct b) (continuous_const (y := halfTime))).tendsto 0
  have m : Tendsto (fun t : unitInterval => (1-t) * pace c c cross + t * pace a b cross)
      (𝓝 0) (𝓝 (pace c c cross)) := by
    have q := continuous_subtype_val.tendsto (0 : unitInterval)
    simpa using ((q.const_sub 1).mul_const (pace c c cross)).add (q.mul_const (pace a b cross))
  have e := domains.edge.convex k h
  have f := psq_limit k cross (l a) (l b) (.of_forall e) m (.of_forall (k.convex_pace h _))
  have g := psq_limit k cross l' l' (.of_forall fun t => (e t).center) m
    (.of_forall fun t => (e t).pace_hub.trans (k.convex_pace h _ t))
  simpa [_root_.two_mul,slack] using (f.const_mul 2).sub g

lemma Gem.bare_price (g : Gem a b D) (α γ : ℝ) :
    symmetric a b α γ = D.p (l α γ 1) (l α γ 1) := by
  change (psq .. + psq ..) / 2 = _
  rw [g.read_sq,g.read_sq,g.turn_right]
  ring

omit [Digit] [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] in
lemma star_l10 (z : ℂ) : star (l 1 0 z) = l 0 1 z := by
  ext (_|_) (_|_) : 2 <;> simp [Matrix.star_apply,l]

lemma Edge.bare_term (h : Edge a b) {B} (f : Formula general glCoord (pair a b) B D)
    {z : ℂ} (hz : z = 1 ∨ z = Complex.I) :
    D.p (hermPart z) (skewPart z) = bare a b / 4 := by
  have e (α γ : ℝ) : symmetric a b α γ = D.p (l α γ z) (l α γ z) := by
    obtain ⟨_,g⟩ := h.gem
    rw [g.bare_price, ← h.read_sq f, g.read_sq]
    rcases hz with rfl|rfl
    · rfl
    · exact (g.turn_right ..).symm
  rw [bare,e,e,skewPart,hermPart,star_l10]
  simp only [map_smul,map_add,map_sub,smul_apply,add_apply,smul_eq_mul]
  rw [D.symm (l 0 1 z) (l 1 0 z)]
  ring

lemma Gem.bare_cross (g : Gem a b D) :
    2 * bare a b = D.p cross spin + D.p spin cross := by
  have e := g.edge.bare_term g.reading (.inl rfl)
  rw [skewPart,hermPart,star_l10,
    show l 1 0 1 = swing (1/2) (1/2) by rw [swing_l]; norm_num,
    show l 0 1 1 = swing (1/2) (-(1/2)) by rw [swing_l]; norm_num] at e
  simp [swing] at e
  rw [D.symm spin cross]
  rw [D.symm spin cross] at e
  linarith only [e]

lemma Edge.bare_swing (h : Edge a b) (r s : ℝ) :
    psq a b (swing r s) =
    r^2 * psq a b cross + s^2 * psq a b spin + r * s * (2 * bare a b) := by
  obtain ⟨_,g⟩ := h.gem
  simp [g.read_sq,g.bare_cross,swing]
  ring

omit [Digit] [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] in
lemma cross_swap (α γ : ℝ) :
    SemiconjBy cross (l α γ 1) (l γ α 1) ∧
    SemiconjBy cross (-l α γ Complex.I) (l γ α Complex.I) := by
  simp [SemiconjBy,cross,l_eq,two_mul]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo]

lemma Edge.bare_diag (h : Edge a a) : bare a a = 0 := by
  obtain ⟨_,g⟩ := h.gem
  rw [bare,g.bare_price,g.bare_price,sub_eq_zero]
  exact g.reading.square_wire g.reading tariff vet_cross (Tape.cross_pair a a)
    (cross_swap 0 1).1

variable (p : Matches P)
include p

lemma Edge.flip (h : Edge a b) (α γ : ℝ) :
    P.M a b α γ + P.M b a γ α = 2 * psq a b (l α γ 1) := by
  obtain ⟨_,g⟩ := h.gem
  obtain ⟨_,g'⟩ := (domains.edge.rev h).gem
  obtain ⟨f,f'⟩ := cross_swap α γ
  rw [g.measure p, g'.measure p, g.read_sq,
    g.reading.bill_wire g'.reading tariff vet_cross (Tape.cross_pair a b) f f']
  simp [Dial.bill,g.turn_right]
  ring

lemma Edge.diagonal_M (sp : UnitaryActionLaws) (h : Edge a a) (r s : ℝ) :
    P.M a a (r+s) (r-s) = r^2 * psq a a cross := by
  obtain ⟨_,g⟩ := h.gem
  rw [g.diagonal sp p, g.read_sq,g.line sp]
  ring

lemma Edge.contrast_diag (sp : UnitaryActionLaws) (h : Edge a a) (full : Bool) :
    contrast P full a a = 0 := by
  cases full
  · exact h.bare_diag
  · change P.M a a 1 0 - P.M a a 0 1 = 0
    simp [gem_diagonal p sp h.1 h.finite]

variable [Meter] [Laws]

lemma Edge.gap (sp : UnitaryActionLaws) (h : Edge a b) (r s : ℝ) :
    r^2 * psq (hub a b) (hub a b) cross ≤
      psq a b (swing r (-s)) + 2*r*s * (P.X a b - P.Y a b) := by
  have m := (Laws.atA p).convex_M h (domains.edge.rev h) halfTime (r+s) (r-s)
  rw [← h.center.diagonal_M p sp r s,hub]
  rw [chord_halfTime_symm b a,coe_halfTime] at m
  refine m.trans ?_
  rw [swing_l, ← sub_eq_add_neg, sub_neg_eq_add,
    eq_sub_of_add_eq' (h.flip p (r-s) (r+s))]
  rw [(Meter.atA p).quadratic h,(Meter.atA p).quadratic h]
  exact le_of_eq (by ring)

lemma Edge.ceiling (sp : UnitaryActionLaws) (h : Edge a b) (r s : ℝ) (full : Bool) :
    psq a b (swing r s) ≤ r^2 * slack a b + 2*s^2 * psq a b spin +
      2*r*s * contrast P full a b := by
  rw [h.bare_swing,slack]
  cases full <;> simp only [contrast, Bool.false_eq_true, ↓reduceIte]
  · have f : psq (hub a b) (hub a b) cross ≤ psq a b cross :=
      pow_le_pow_left₀ (pace_nn ..) h.pace_hub 2
    have n : 0 ≤ psq a b spin := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg r),mul_nonneg (sq_nonneg s) n]
  · have g := h.gap p sp r s
    rw [h.bare_swing] at g
    linarith only [g]

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
