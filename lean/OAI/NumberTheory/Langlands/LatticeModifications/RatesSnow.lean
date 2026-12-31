module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Coal
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeTest
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Sparse nets of worker detectors

The special target added for negative pricing need not merge into the detected net.
Only the members of the net must be mutually negative-tested. After adding the
target this may fail at a *single* member; we then use a short-time gap on this pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology Coal

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

variable {m : Micro} {w : Stock m} {R : Reel S.clock}

variable {q : l.Quake} {s : Bool}

def Shield (U : Set l.J) (r : ℝ) (x y : q.Site s) : Prop :=
  ¬ Site.Shadow U r x y ∧
    ∀ z, Site.Shadow U r x z → ¬ Site.Shadow U r y z

def Far (U : Set l.J) (r : ℝ) (multi : Bool) (x y : q.Site s) : Prop :=
  ∀ w : l.Window, w.2.1 ∈ U → w.1 ∈ S.chart.cube r → (x.window w).Common y →
    multi = true ∧ ¬ SameReduction (x.window w).string y.string

lemma far {U : Set l.J} {r : ℝ} {multi} {x y : q.Site s} (h : ¬ Site.Shadow U r x y) :
    Far U r multi x y := fun w h1 h2 h3 => False.elim (h ⟨w,h1,h2,h3⟩)

variable {K : LabelKit} {G : Geo K}

/-- Negative pair of tests, fixed net ambient bank. -/
structure Duel (U : Set l.J) (r : ℝ) (multi : Bool)
    {A : Lab K} (played : q.Site s → Echo G A → Prop)
    (ρ E loss gap cost : ℝ) : Prop where
  positive : 0 < gap
  lower : gap ≤ cost
  sparse : loss * cost ≤ gap^2 / 2000
  pair {x y a b} (hx : played x a) (hy : played y b)
      (hf : Far U r multi x y) (hs : Site.Shadow U r x y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t^2 * gap ≤ ρ * dist (a.point t) (b.point t)^2
  test {I : Type} {x : I → q.Site s} {y : I → Echo G A}
      (h : ∀ j, played (x j) (y j))
      (i) (hs : ∀ j, j ≠ i → ¬ Site.Shadow U r (x i) (x j)) :
    NegativeTest ρ E cost gap 0 (fun j => (y j).point) i

variable {U : Set l.J} {r : ℝ} {multi : Bool} {A : Lab K}
  {played : q.Site s → Echo G A → Prop}
  {E loss gap cost : ℝ}

private lemma Duel.sparsity
    (h : Duel U r multi played (workerClock m) E loss gap cost)
    (hl : 0 ≤ loss)
    (n : Net G A) (x : n.Idx → q.Site s)
    (hx : ∀ i, played (x i) (n.ray i))
    (he : ∀ i, n.loss i ≤ loss)
    (hs : Pairwise fun i j ↦ Shield U r (x i) (x j))
    {δ} (hd : δ ≤ loss) :
    n.Sparse m E δ ∧
    ∀ {y a}, played y a → (∀ i, Far U r multi (x i) y) →
       (n.add a 0).Sparse m E δ := by
  constructor
  · refine ⟨loss, hd, he, cost, gap, fun _ => True, h.positive, h.lower, h.sparse,
      fun _ _ _ _ _ _ => Or.inl trivial, fun i _ => h.test hx i ?_, ?_⟩
    · exact fun j hji ↦ (hs hji.symm).1
    · exact fun _ _ bad ↦ False.elim (bad trivial)
  intro y a hy hf
  let ok (i : Option n.Idx) := i.elim False (fun j ↦ ¬ Site.Shadow U r (x j) y)
  have avoid {i} (hi : ¬ ok (some i)) : Site.Shadow U r (x i) y :=
    not_not.mp hi
  have bad {i j} (ne : (some i : Option n.Idx) ≠ some j)
      (hi : ¬ ok (some i)) (hj : ¬ ok (some j)) : False :=
    (hs (fun e ↦ ne (congrArg some e))).2 y (avoid hi) (avoid hj)
  refine ⟨loss, hd, ?_, cost, gap, ok, h.positive, h.lower, h.sparse, ?_, ?_, ?_⟩
  · rintro (_|i)
    · exact hl
    · exact he i
  · intro i j k h1 h2 h3
    by_contra! h'
    rcases i with _ | i <;> rcases j with _ | j
    · exact h1 rfl
    · rcases k with _|k
      · exact h2 rfl
      exact bad h3 h'.2.1 h'.2.2
    · rcases k with _|k
      · exact h3 rfl
      exact bad h2 h'.1 h'.2.2
    · exact bad h1 h'.1 h'.2.1
  · rintro (_|i) hi
    · exact False.elim hi
    apply h.test (x := fun j : Option n.Idx => j.elim y x)
    · rintro (_|j)
      · exact hy
      · exact hx j
    · rintro (_|j) ne
      · exact hi
      · exact (hs (fun e => ne (congrArg some e.symm))).1
  · rintro (_|i) (_|j) hi hj ne
    · exact False.elim (ne rfl)
    · filter_upwards [h.pair (hx j) hy (hf j) (avoid hj)] with t ht
      rw [dist_comm]
      exact ht
    · exact h.pair (hx i) hy (hf i) (avoid hi)
    · exact False.elim (bad ne hi hj)

variable {B : RateAtlas K} {k : Hire w R} {g : R.Groups} {i : Option g.Color}
  {t : Tuner} {Q : Choir B G p} {a : Arena l} {c : S.clock.Color}

private def Faced (q : l.Quake) (s : Bool)
    (k : Hire w R) (g : R.Groups) (i) (t : Tuner)
    (Q : Choir B G p) (n : ℕ) (D : Set (AutoSpace S.n F)) (c : S.clock.Color)
    (x : q.Site s)
    (z : Echo G ((k.raw t S.chassis).bank B g i)) : Prop :=
  x.label ∈ D ∧ ∃ f, FrostMatch k g i n c x f ∧ (k.raw t S.chassis).echo Q g f i = z

private structure DuelReady (q : l.Quake) (s : Bool)
    (k : Hire w R) (a : Arena l) (t : Tuner)
    (Q : Choir B G p) (c : S.clock.Color)
    (hit : ℝ) : Prop where
  gap : hit ≤ a.gap
  fee : hit = size S.clock * a.err + size S.clock * a.err
  err : 0 < a.err
  ratio : a.big * m.rowScale true ≤ a.small * m.rowScale false
  mismatch (x y : q.Site s) : x.Common y → ¬ SameReduction x.string y.string →
    ∃ b, ∀ v j, hit ≤ x.mismatch y (S.dial c v) b j / 2 - a.tol
  note (j) :
    let b := k.raw t S.chassis
    Combat a (S.dial c (k.variant j)) (R.summand j.1) (k.recut j).val
      (fun x : q.Site s ↦ b.note Q j
        (x.path (S.dial c (k.variant j)) (R.summand j.1) (k.recut j).val))
      (m.rowScale (k.finer j)) (workerClock m) (R.wt m j.1)
      (R.wt m j.1 * b.variance Q j)

variable {hit : ℝ}

open Classical in
private def tilt (a : Arena l) (hit : ℝ) (v u : Coal.Tag S.clock) : ℝ :=
  (if v = u then hit else 0) - a.err

private lemma tilt_le (h : DuelReady q s k a t Q c hit) (v : Coal.Tag S.clock) :
    tilt a hit v v ≤ hit := by simp [tilt, h.err.le]

private lemma tilt_miss {u v : Coal.Tag S.clock} (h : u ≠ v) :
    tilt a hit u v = -a.err := by simp [tilt, h]

private lemma tilt_mix (h : DuelReady q s k a t Q c hit) (l : Blend k g i multi)
    (v : Coal.Tag S.clock) :
    ∑ j : g.Part i, R.wt m j.val.1 * tilt a hit v (l.tag j) =
      g.mass m i * a.err := by
  rw [l.mix (tilt a hit v)]
  classical
  simp only [tilt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ * (hit - size S.clock * a.err) = _
  rw [h.fee, add_sub_cancel_right, ← mul_assoc, div_mul_cancel₀ _ (size_pos _).ne']

private lemma DuelReady.test (h : DuelReady q s k a t Q c hit)
    (l : Blend k g i multi)
    {I : Type} {x : I → q.Site s} {y : I → Echo G _}
    (hy : ∀ j, Faced q s k g i t Q a.n a.D c (x j) (y j))
    (j) (hs : ∀ j', j' ≠ j → ¬ Site.Shadow a.U (a.big*m.rowScale true) (x j) (x j')) :
    NegativeTest (workerClock m) ((k.raw t S.chassis).energy Q m g i)
      (g.mass m i * a.cost) (g.mass m i * a.err) 0 (fun z => (y z).point) j := by
  choose f hf e using fun j ↦ (hy j).2
  have ha j : a.Allows (x j) :=
    ⟨((x j).plate_thick _).mpr (hf j).1, (hy j).1⟩
  simp only [← e]
  rw [← tilt_mix h l none]
  apply Band.negative
  intro u
  simp only [fun z ↦ (hf z).2 u]
  apply (h.note u).negative x j ha
  by_cases hu : l.tag u = none
  · rw [hu]
    obtain ⟨h1,h2⟩ := l.fine hu
    exact Or.inr ⟨(tilt_le h _).trans h.gap, h2, by rw [h1]; exact hs⟩
  · exact Or.inl (tilt_miss (Ne.symm hu)).le

private lemma DuelReady.pair (h : DuelReady q s k a t Q c hit)
    (l : Blend k g i multi)
    {x y : q.Site s} {u v}
    (hu : Faced q s k g i t Q a.n a.D c x u)
    (hv : Faced q s k g i t Q a.n a.D c y v)
    (hf : Far a.U (a.big*m.rowScale true) multi x y)
    (hs : Site.Shadow a.U (a.big*m.rowScale true) x y) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), d^2 * (g.mass m i * a.err) ≤
      workerClock m * dist (u.point d) (v.point d)^2 := by
  obtain ⟨hx, f, fx, rfl⟩ := hu
  obtain ⟨hy, f', fy, rfl⟩ := hv
  have hx' : a.Allows x := ⟨(x.plate_thick _).mpr fx.1, hx⟩
  have hy' : a.Allows y := ⟨(y.plate_thick _).mpr fy.1, hy⟩
  obtain ⟨w, hw, hd, hc⟩ := hs
  obtain ⟨hm,hne⟩ := hf w hw hd hc
  obtain ⟨b,hb⟩ := h.mismatch _ _ hc hne
  let r := k.raw t S.chassis
  have each (j : g.Part i) : ∀ᶠ d in 𝓝[>] (0:ℝ),
      d^2 * (R.wt m j.val.1 * tilt a hit (some b) (l.tag j)) ≤
        workerClock m * dist ((r.note Q j (f j)).point d) ((r.note Q j (f' j)).point d)^2 := by
    have pos := R.wt_pos m j.val.1
    by_cases hj : l.tag j = some b
    · obtain ⟨coarse, eq⟩ := l.coarse hm hj
      have hd' : w.1 ∈ S.chart.cube (a.small * m.rowScale (k.finer j.val)) := by
        rw [coarse]
        exact S.chart.cube_mono h.ratio hd
      filter_upwards [(h.note j).clash hx' hy' hw hd' hc] with d hd
      rw [fx.2 j, fy.2 j, hj]
      refine le_trans ?_ hd
      gcongr
      rw [eq]
      exact (tilt_le h _).trans (hb ..)
    · filter_upwards with d
      rw [tilt_miss (Ne.symm hj)]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos pos.le (by simpa using h.err.le)))
        (mul_nonneg (workerClock_pos m).le (sq_nonneg _))
  filter_upwards [eventually_all.mpr each] with d hd
  rw [Band.dist_echo, ← tilt_mix h l (some b), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hd j

private lemma DuelReady.duel (h : DuelReady q s k a t Q c hit)
    (l : Blend k g i multi) {η}
    (hη : η * max a.cost a.err ≤ a.err^2 / 2000) :
    Duel a.U (a.big * m.rowScale true) multi (Faced q s k g i t Q a.n a.D c)
      (workerClock m) ((k.raw t S.chassis).energy Q m g i)
      (g.mass m i * η) (g.mass m i * a.err) (g.mass m i * max a.cost a.err) where
  positive := mul_pos l.pos h.err
  lower := mul_le_mul_of_nonneg_left (le_max_right ..) l.pos.le
  sparse := by linear_combination (g.mass m i)^2 * hη
  pair := h.pair l
  test hy i hs := (h.test l hy i hs).mono
    (mul_le_mul_of_nonneg_left (le_max_left ..) l.pos.le) le_rfl

def SnowBank (l : S.Scope p) (t : Tuner) (n : ℕ) (U : Set l.J) (a : S.QuakeShape)
    (s : Bool) (c : S.clock.Color) (big η : ℝ) (D : Set (AutoSpace S.n F))
    (m : Micro) : Prop :=
  ∀ {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups} {i multi},
    Blend k g i multi →
    ∀ {K : LabelKit} {G : Geo K} {B : RateAtlas K} {Q : Choir B G p}, Q.Valid →
      ∀ {q : l.Quake}, q.shape = a →
      ∀ {I : Type} [Fintype I] {x : I → q.Site s},
        (∀ j, (x j).label ∈ D) →
        Pairwise (fun j j' => Shield U (big*m.rowScale true) (x j) (x j')) →
      ∀ {f : I → R.Film S.chassis p}, (∀ j, FrostMatch k g i n c (x j) (f j)) →
      ∀ {loss δ}, loss ≤ g.mass m i * η → δ ≤ loss →
        let b := k.raw t S.chassis
        let net := b.sprig Q g i f loss
        let E := b.energy Q m g i
        net.Sparse m E δ ∧
          ∀ {y : q.Site s} {z}, FrostMatch k g i n c y z → y.label ∈ D →
            (∀ j, Far U (big*m.rowScale true) multi (x j) y) →
            (net.add (b.echo Q g z i) 0).Sparse m E δ

private theorem snow_aux {t : Tuner} {L : ℝ} (hs : Sound S t L)
    (ha : ArmedLaw l) (hd : Detection l)
    (ratio : ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ m in comap Micro.M atTop,
      a*m.rowScale true ≤ b*m.rowScale false)
    (n : ℕ) (B : ℝ) :
    ∃ U : Set l.J, 1 ∈ U ∧ IsCompact U ∧
    ∀ (a : S.QuakeShape) (s : Bool) (C : Set S.clock.Color),
      IsCompact C → (∀ c ∈ C, Ordered p a s c) →
      ∃ big > 0, ∃ η > 0, ∀ D, IsCompact D →
        ∀ᶠ m in comap Micro.M atTop, ∀ c ∈ C, ‖c‖ ≤ B →
          SnowBank l t n U a s c big η D m := by
  obtain ⟨U, h1, hU, ready⟩ := ha n B
  refine ⟨U, h1, hU, ?_⟩
  intro a s C hC hc
  obtain ⟨d,dpos,dscore⟩ := hd.mismatch hC hc
  obtain ⟨big,hb,gap,hg,ready⟩ := ready L hs.pos
  let hit := min gap (d/4)
  have hh : 0 < hit := by unfold hit; positivity
  have hn := size_pos S.clock
  let e := hit/2 / size S.clock
  have he : 0 < e := by unfold e; positivity
  obtain ⟨cost,hcost,ready⟩ := ready e he
  obtain ⟨small,hsmall,ready⟩ := ready hit hh
  let η := (e^2/2000) / max cost e
  have hp : 0 < η := by unfold η; positivity
  refine ⟨big,hb,η,hp,?_⟩
  intro D hD
  obtain ⟨k₀,ready⟩ := ready D hD
  filter_upwards [ready, hs.raw k₀, ratio _ _ hb hsmall] with m ha' hm hr
  intro c hc' cb w R k g i multi blend K G A Q hQ q hq I _ x hx hpair f hf loss δ hl hδ
  let arena : Arena l := ⟨n, D, U, big, gap, e, cost, hit, small⟩
  have H : DuelReady q s k arena t Q c hit := by
    refine ⟨min_le_left .., ?_, he, hr, ?_, ?_⟩
    · rw [show arena.err = hit/2 / size S.clock from rfl, mul_div_cancel₀ _ hn.ne']
      ring
    · intro x y h h'
      obtain ⟨b, hb⟩ := dscore hq h h'
      refine ⟨b, fun v j => ?_⟩
      rw [show arena.tol = hit from rfl]
      linarith [show hit ≤ d / 4 from min_le_right .., hb _ hc' v j]
    · intro j
      exact (hm k).note_combat ha' m hQ (hq.symm ▸ hc c hc') cb _ _ j
  have heq : η * max cost e ≤ e ^ 2 / 2000 :=
    (div_mul_cancel₀ _ (by positivity : max cost e ≠ 0)).le
  let b := k.raw t S.chassis
  obtain ⟨left,right⟩ := (H.duel blend heq).sparsity (mul_nonneg blend.pos.le hp.le)
    (b.sprig Q g i f loss) x
    (fun j => ⟨hx j, _, hf j, rfl⟩)
    (fun _ => hl) hpair (hδ.trans hl)
  exact ⟨left, fun h h' => right ⟨h', _, h, rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace OAI.NumberTheory.Langlands.LatticeModifications.Micro

open Real Speed Filter _root_.Topology

variable (m : Micro)

lemma rowScale_pos (b) : 0 < m.rowScale b := by
  unfold rowScale
  cases b <;> simp <;> positivity

lemma rowScale_le (b) : m.rowScale true ≤ m.rowScale b := by
  cases b
  · simp only [rowScale, ↓reduceIte, Bool.false_eq_true, finerBlur, ordinaryBlur]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold dyad
    rw [← Real.rpow_natCast]
    have := m.lg_gt.le
    have : 0 < log 2 := by positivity
    gcongr <;> norm_num
  · exact le_rfl

lemma coldSide_pos : 0 < m.coldSide := Real.exp_pos _

private lemma lg_lim : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
  tendsto_log_atTop.comp tendsto_comap

private lemma gap (c a : ℝ) (ha : 0 < a) (ha' : a < 6.2) :
    ∀ᶠ m in comap Micro.M atTop, c + m.lg ^ a ≤ m.lg ^ (6.2:ℝ) := by
  filter_upwards [((tendsto_rpow_atTop ha).comp lg_lim).eventually (eventually_ge_atTop c),
    ((tendsto_rpow_atTop (sub_pos.mpr ha')).comp lg_lim).eventually (eventually_ge_atTop 2)]
    with m (h : c ≤ m.lg ^ a) (h' : 2 ≤ m.lg ^ (6.2-a))
  rw [Real.rpow_sub m.lg_pos, le_div_iff₀ (by positivity)] at h'
  linarith

lemma scale_cold (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m in comap Micro.M atTop, a * m.rowScale true ≤ m.coldSide := by
  filter_upwards [gap (log a) 6.15 (by norm_num) (by norm_num)] with m h
  rw [← log_le_log_iff (mul_pos ha (m.rowScale_pos true)) m.coldSide_pos,
    log_mul ha.ne' (m.rowScale_pos true).ne']
  change _ + log (dyad _ / exp _) ≤ log (exp _)
  rw [log_div (by positivity) (by positivity), log_exp, log_exp]
  linarith [log_dyad_le (-(m.lg^(6.2:ℝ))), show 0 < m.lg^3 from by positivity]

lemma scale_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ m in comap Micro.M atTop, a*m.rowScale true ≤ b*m.rowScale false := by
  filter_upwards [gap (log a - log b + log 2) (6:ℕ) (by norm_num) (by norm_num)] with m h
  rw [Real.rpow_natCast] at h
  change a * (dyad _ / m.bandwidth) ≤ b * (dyad _ / m.bandwidth)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),
    log_mul ha.ne' (by positivity), log_mul hb.ne' (by positivity)]
  linarith [log_dyad_le (-(m.lg^(6.2:ℝ))), lt_log_dyad (-(m.lg^6))]

lemma coldSide_lim :
    Tendsto coldSide (comap Micro.M atTop) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 6.15)).comp lg_lim))
    (.of_forall coldSide_pos)

lemma scale_lim : Tendsto (fun m => rowScale m true) (comap Micro.M atTop) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (coldSide_lim.mono_right nhdsWithin_le_nhds) (.of_forall fun m => (m.rowScale_pos _).le)
      (by simpa using scale_cold 1 one_pos)
  · exact .of_forall (fun m => m.rowScale_pos _)

lemma lg_charge (r s c : ℝ) (hs : 0 < s) :
    ∀ᶠ m in comap Micro.M atTop, c * m.lg ^ r ≤ m.M ^ s := by
  have h : Tendsto (fun x : ℝ => c * (log x ^ r / x ^ s)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.const_mul c)
  filter_upwards [((h.comp (tendsto_comap (f := Micro.M))).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))] with m (hm : c * (m.lg^r / m.M^s) ≤ 1)
  rwa [← mul_div_assoc, div_le_one (by positivity)] at hm

lemma scale_count (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m in comap Micro.M atTop, c ≤ Rates.pot m.M 0.0001 * m.rowScale true ^ d := by
  filter_upwards
    [lg_charge 6.2 0.0001 (3*d) (by norm_num),
      lg_charge (3:ℕ) 0.0001 (3*d) (by norm_num),
      lg_charge 0 0.0001 (3*(log c+d*log 2)) (by norm_num)]
    with m h h' h''
  rw [Real.rpow_natCast] at h'
  rw [Real.rpow_zero] at h''
  change c ≤ exp _ * (dyad _ / exp _) ^ d
  rw [← log_le_log_iff hc (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_div (by positivity) (by positivity), log_exp, log_exp]
  linarith [mul_le_mul_of_nonneg_left (lt_log_dyad (-(m.lg^(6.2:ℝ)))).le
    (Nat.cast_nonneg d)]


end OAI.NumberTheory.Langlands.LatticeModifications.Micro

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

def SnowRings (S : FieldSetup F) (t : Tuner) (b η : ℝ) (m : Micro) : Prop :=
  ∀ {w : Stock m} {R : Reel S.clock} (k : Hire w R) (g : R.Groups) (i),
    FrostRings k g i t (4 * (b * m.rowScale true)) (g.mass m i * η)

def SnowLaw (l : S.Scope p) (t : Tuner) : Prop :=
  ∀ n B, ∃ U : Set l.J, 1 ∈ U ∧ IsCompact U ∧
    ∀ (a : S.QuakeShape) (s : Bool) (C : Set S.clock.Color),
      IsCompact C → (∀ c ∈ C, Ordered p a s c) →
      ∃ big > 0, ∃ η > 0, ∃ b > 0, ∀ D, IsCompact D →
        ∀ᶠ m in comap Micro.M atTop, SnowRings S t b η m ∧
          ∀ c ∈ C, ‖c‖ ≤ B → SnowBank l t n U a s c big η D m

theorem snowLaw {t : Tuner} {L : ℝ} (hs : Sound S t L)
    (hc : BandContact S t)
    (ha : ArmedLaw l) (hd : Detection l) :
    SnowLaw l t := by
  obtain ⟨v,hv,hr,-⟩ := hc
  intro n B
  obtain ⟨U,hU1,hU,snow⟩ := snow_aux hs ha hd Micro.scale_ratio n B
  refine ⟨U,hU1,hU,?_⟩
  intro a s C hC o
  obtain ⟨big,hb,η,hη,snow⟩ := snow a s C hC o
  let e := min 1 (√η / 4)
  have he : 0 < e := by unfold e; positivity
  refine ⟨big,hb,η,hη,v*e^16/4,by positivity,?_⟩
  intro D hD
  have hsoot : Tendsto Micro.soot (comap Micro.M atTop) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by decide)).comp Micro.lg_lim)
  filter_upwards [snow D hD, hr, hsoot.eventually (ge_mem_nhds (by positivity : 0 < e/10))]
    with m hm hr (hs : m.soot ≤ e/10)
  refine ⟨?_,hm⟩
  have leakage : (e + 10*m.soot)^2 ≤ η / 4 := by
    have he' : e ≤ √η / 4 := min_le_right ..
    rw [show η/4 = (√η/2)^2 by rw [div_pow, sq_sqrt hη.le]; ring]
    have := m.soot_pos
    gcongr
    linarith
  intro w R k g i p K G A Q hq x y hx hy d B u hpos hB hm w' h hw hh
  refine (hr k).rings hq hx hy ⟨he.le, min_le_left ..⟩ hpos hB ?_
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) ?_
  · intro j
    obtain ⟨b,hb,hbj⟩ := hm j
    refine ⟨b, S.chart.cube_mono ?_ hb, hbj⟩
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (m.rowScale_le _) (by positivity)
  · rw [show (k.raw t S.chassis).zoom = m from rfl]
    have : 0 ≤ g.mass m i := Finset.sum_nonneg fun j _ => (R.wt_pos m j.val.1).le
    linear_combination hh + d/2 * hw + (d/2 * g.mass m i) * leakage

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
