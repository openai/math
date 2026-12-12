module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Transverse
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DilationSpeed
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Restrictions
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FamilyCompatibility

/-!
# Signs and diamonds

Towards G7. Still assuming numerical estimates (`HodgeGridConstruction`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT

variable [Digit]

/-! ### Finite interpolation comparisons -/

section

variable {A : Arena} {t : Therm} {a b a' b' : ComplexState A t Unit}
variable {s : Bool} {R ε ε' w : ℝ}

/-- Converting to new units. -/
lemma StateSpace.Interpolates.weaken
    (hi : Interpolates s a b R ε 1) (hw : 0 ≤ w) (he : w * ε ≤ ε') :
    Interpolates s a b R ε' w := by
  intro f hf maps
  obtain ⟨u, h, bound⟩ := hi f hf maps
  rw [one_mul] at bound
  exact ⟨u, h, (mul_le_mul_of_nonneg_left bound hw).trans he⟩

open Metric

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

lemma StateSpace.continuous_graphValue (a b : ComplexState A t Unit) :
    Continuous (a.graphValue b) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (StateSpace.continuousAt_wire (upper z, pair a b) (Vec.vet_upper z)).comp
    (f := fun x => (upper x, pair a b))
    (Vec.upper_cont.prodMk (continuous_const (y := pair a b))).continuousAt

omit [Digit] [StateLaws] in
lemma Grid.Disc.circle {f : ℂ → ℂ} (h : Disc s f) :
    Continuous (fun z : Circle => f z) := by
  have on : ContinuousOn f (closure (ball 0 1)) := by
    cases s
    · simpa using h.continuousOn.star
    · exact h.continuousOn
  exact on.comp_continuous continuous_subtype_val (by
    intro z; rw [closure_ball _ (by norm_num)]
    exact sphere_subset_closedBall z.prop)

lemma StateSpace.graph_dist (a b a' b' : ComplexState A t Unit) (z : ℂ) :
    dist (a.graphValue b z) (a'.graphValue b' z) = dist (pair a b) (pair a' b') :=
  (isometry_wire (Vec.vet_upper z)).dist_eq _ _

lemma StateSpace.Interpolates.transfer
    (hi : Interpolates s a b R ε w) (hw : 0 ≤ w)
    (he : 2 * ε + 8 * (w * dist (pair a' b') (pair a b) ^ 2) ≤ ε') :
    Interpolates s a' b' R ε' w := by
  intro f hf maps
  obtain ⟨u, h, bound⟩ := hi f hf maps
  let v : C(Circle, ComplexState A t Bool) :=
    ⟨_, (continuous_graphValue a' b').comp hf.circle⟩
  have g (z : Circle) : v z = a'.graphValue b' (f z) := rfl
  refine ⟨v, g, ?_⟩
  have corner : dist (wCenter u) (wCenter v) ≤ dist (pair a' b') (pair a b) := by
    rw [dist_comm]; simpa [h, g, graph_dist] using dist_wCenter_le v u
  have q := (dist_triangle4 (a'.graphValue b' (f 0))
    (a.graphValue b (f 0)) (wCenter u) (wCenter v)).trans (add_le_add_right corner _)
  rw [graph_dist] at q
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg q 2) hw)
    (le_trans ?_ he)
  nlinarith [mul_nonneg hw (sq_nonneg (dist (a.graphValue b (f 0)) (wCenter u)
    - 2 * dist (pair a' b') (pair a b)))]
end

variable [FullBandLaws] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {a b : ComplexBand B t Unit} {x y : ComplexBandFamily B t Unit} {s : Bool}

lemma BandFamily.Shows.asPair (hx : x.Shows a) (hy : y.Shows b) :
    (x.asPair y).Shows (a.twins b) := by
  rw [BandFamily.asPair_eq]
  exact Shows.cfamily (by rintro (_|_); exact hx; exact hy)

lemma BandFamily.Shows.graph (hx : x.Shows a) (hy : y.Shows b) (p) :
    (x.graph y p).Shows (a.graph b p) :=
  (hx.asPair hy).wire (.of_forall fun i => by
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr (Vec.vet_upper (p i)))

lemma BandFamily.Interpolation.transfer (h : x.Interpolation s y)
    {u v} (hx : x.Shows a) (hy : y.Shows b)
    (hu : BandFamily.Shows u a) (hv : BandFamily.Shows v b) :
    u.Interpolation s v := by
  intro R hR ε hε
  have ti : Tendsto (fun i => B.weight i * dist (pair (u i) (v i)) (pair (x i) (y i)) ^ 2)
      B.U (𝓝 0) :=
    trim_eq_zero_iff.mp (((hu.asPair hv).sq (hx.asPair hy)).trans (FullBand.sq_self _))
  filter_upwards [h R hR (ε/4) (by positivity),
    ti.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))] with i interp bound
  exact interp.transfer (B.nonneg i) (by linarith)

lemma BandFamily.Shows.signed (hx : x.Shows a) (hy : y.Shows b) (s) :
    a.Signed s b ↔ x.Interpolation s y :=
  ⟨fun h => Interpolation.transfer h a.shows b.shows hx hy,
   fun h => h.transfer hx hy a.shows b.shows⟩

omit [FullBandLaws] [B.VanishingBatch] in
lemma BandFamily.Good.ready (h : x.Good) : ∀ᶠ i in B.U, Grid.Ready (x i) :=
  (h.localized.and h.maxwell).mono fun _ q => ⟨q.1, q.2⟩

namespace Grid

variable {P : PairGauge} {r : GridRateBounds}

lemma Across.diamond (ac : Across P B t r)
    (hx : x.Good) (hy : y.Good) (hlip : ∀ᶠ i in B.U, PairLip (x i) (y i))
    (h : Tendsto (fun i => B.weight i * P.H (x i) (y i)) B.U (𝓝 0)) :
    (x.obj ⊓ y.obj).Signed true y.obj ∧ x.obj.Signed true (x.obj ⊔ y.obj) ∧
    (x.obj ⊓ y.obj).Signed false x.obj ∧ y.obj.Signed false (x.obj ⊔ y.obj) := by
  have lo := hx.shows_normalizedLow hy
  have hi := hx.shows_normalizedHigh hy
  have cheap (R ε) (he : 0 < ε) : ∀ᶠ i in B.U,
      B.weight i * (r.disk R * (P.H (x i) (y i) + 1)) ≤ ε := by
    have ti := (h.add (Batch.VanishingBatch.weight (B := B))).const_mul (r.disk R)
    rw [add_zero, mul_zero] at ti
    filter_upwards [ti.eventually (gt_mem_nhds he)] with i hi
    rw [mul_left_comm, mul_add (B.weight i), mul_one]
    exact hi.le
  refine ⟨(lo.signed hy.shows _).mpr ?_, (hx.shows.signed hi _).mpr ?_,
    (lo.signed hx.shows _).mpr ?_, (hy.shows.signed hi _).mpr ?_⟩
  all_goals
    intro R hR ε he
    filter_upwards [hx.ready, hy.ready, hlip, cheap R ε he] with i a b c d
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (ac i).diamond a b c hR
    apply StateSpace.Interpolates.weaken _ (B.nonneg i) d
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
end Grid

/-! ### Pair arithmetic -/

namespace FullBand

lemma twins_mono {c d : ComplexBand B t Unit} (h : a ≤ c) (k : b ≤ d) :
    a.twins b ≤ c.twins d :=
  cfamily_le_iff.mpr (by rintro (_|_); exact h; exact k)

lemma sq_twins (a b c d : ComplexBand B t Unit) :
    (a.twins b).sq (c.twins d) = a.sq c + b.sq d := by
  rw [twins, twins, sq_cfamily]
  simp [pick, add_comm]

lemma onBand_sq_twins (a b c d : ComplexBand B t Unit) (J) :
    ((a.twins b).onBand J).sq ((c.twins d).onBand J) =
      (a.onBand J).sq (c.onBand J) + (b.onBand J).sq (d.onBand J) := by
  rw [twins, twins, onBand_cfamily, onBand_cfamily]
  rw [Obj.sq_relabel (.addEquiv _), ← (Obj.packPi_shows _).sq_eq (Obj.packPi_shows _), Raw.sq_packPi]
  simp [pick, add_comm, Obj.sq]

end FullBand

namespace Grid

open Matrix

omit [FullBandLaws] [B.VanishingBatch] in
lemma uses_upper (u : α → ℂ) :
    ∀ᶠ i in B.U, IsUnit (upper (u i)) :=
  .of_forall fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Vec.vet_upper _))

omit [FullBandLaws] [B.VanishingBatch] in
lemma uses_lower (z : ℂ) :
    ∀ᶠ _ in (B.U : Filter α), IsUnit (lower z) :=
  .of_forall fun _ => (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Vec.vet_lower _))

lemma fixed (ledger : FullBand.Ledger.{0}) (h : a.Maxwell)
    {p} (bounded : Coincidence.Bounded B.U p) :
    a.graph a p = a.twins a := by
  obtain ⟨R,hR⟩ := bounded
  obtain ⟨g, e⟩ := (ledger.extra B t Bool).shear_wire (a := pick a a)
    (fun j => (pick a a j).shows) (by decide : true ≠ false) h le_rfl p R hR
  simp_rw [← Vec.upper_single] at e
  exact (g.wire (uses_upper p)).eq.symm.trans e.eq

lemma fixed_lower (ledger : FullBand.Ledger.{0}) (h : a.Maxwell) (le : a ≤ b) (z : ℂ) :
    (a.twins b).wire (fun _ => lower z) = a.twins b := by
  obtain ⟨g, e⟩ := (ledger.extra B t Bool).shear_wire (a := pick a b)
    (fun j => (pick a b j).shows) (by decide : false ≠ true) h le (fun _ => z) ‖z‖
    (.of_forall fun _ => le_rfl)
  simp_rw [← Vec.lower_single] at e
  exact (g.wire (uses_lower z)).eq.symm.trans e.eq

omit [Digit] [FullBandLaws] in
lemma frame_two : frame = Vec.twoByTwo 0 1 1 1 := by ext (_|_) (_|_) : 2 <;> rfl

lemma at_zero (ledger : FullBand.Ledger.{0}) (h : a.Maxwell) (le : a ≤ b) :
    a.graph b 0 = (b.twins a).wire (fun _ => frame) := by
  let p := b.twins a
  let e := Equiv.swap false true
  let w := Vec.twoByTwo 0 1 1 0
  have hw : ∀ᶠ _ in (B.U : Filter α), IsUnit w :=
    .of_forall fun _ => by simp [w, Matrix.isUnit_iff_isUnit_det, Vec.two_det]
  have perm : p.wire (fun _ => w) = p.creindex e := by
    apply (p.shows.wire hw).eq_of_eventuallyEq (p.shows.creindex e)
    exact .of_forall fun _ => (show w = (1 : Matrix Bool Bool ℂ).submatrix (Equiv.symm e) id
      by ext (_|_) (_|_) : 2 <;> rfl) ▸ StateSpace.wire_perm e _
  have swap : p.wire (fun _ => w) = a.twins b := by
    rw [perm]; unfold p FullBand.twins
    rw [FullBand.creindex_cfamily]
    exact congrArg _ (funext (by rintro (_|_) <;> rfl))
  have change : (fun _ : α => frame) = (fun _ => lower 1) * (fun _ => w) := by
    ext : 1
    simp [w, Vec.lower_two, Vec.two_mul, frame_two]
  rw [change, FullBand.wire_mul (uses_lower _) hw, swap, fixed_lower ledger h le]
  simp [FullBand.graph, Vec.upper_zero]
  exact FullBand.wire_one _

lemma at_one (ledger : FullBand.Ledger.{0}) (h : a.Maxwell) (le : a ≤ b) :
    a.graph b 1 = (a.twins b).wire (fun _ => frame) := by
  let d := diagonal (pick (-1:ℂ) 1)
  have dd : d = Vec.twoByTwo (-1) 0 0 1 := by ext (_|_) (_|_) : 2 <;> rfl
  have du : ∀ᶠ _ in (B.U : Filter α), IsUnit d :=
    .of_forall fun _ => by simp [dd, Matrix.isUnit_iff_isUnit_det, Vec.two_det]
  have change : (fun _ : α => frame) =
      (fun _ => upper 1) * ((fun _ => lower (-1)) * (fun _ => d)) := by
    ext : 1
    simp [dd, Vec.lower_two, Vec.upper_two, Vec.two_mul, frame_two]
  have minus : (a.twins b).wire (fun _ => d) = a.twins b := by
    rw [FullBand.twins, FullBand.wire_diagonal_cfamily _ (.of_forall fun _ => by
      rintro (_|_) <;> simp [pick])]
    congr 1
    funext i; cases i
    · simp only [pick, Bool.false_eq_true, ↓reduceIte]
      rw [h.wire_scalar _ (.of_forall fun _ => by simp)]
      simp; exact FullBand.dial_zero _
    · simp [pick]; exact FullBand.wire_one _
  rw [change, FullBand.wire_mul (uses_upper (fun _ => 1)) ?_, FullBand.wire_mul (uses_lower _) du,
    minus, fixed_lower ledger h le]
  · rfl
  · exact ((uses_lower _).and du).mono fun _ q => q.1.mul q.2

end Grid

open scoped Alphabet in
lemma FullBand.exists_resolved {I : Type} [Finite I] (a b : FullBand B t I) :
    ∃ J, a.Resolved b J := by
  have e : ∀ᶠ i in B.U, ∃ n, |((B.arena i).length ((b.rep i).rho n) -
      (B.arena i).length ((a.rep i).rho n)) -
      ((b.rep i).length - (a.rep i).length)| ≤ 1 := by
    filter_upwards [a.shows.live.localized, b.shows.live.localized] with i x y
    have g := (StateSpace.tendsto_length y).sub (StateSpace.tendsto_length x)
    simp_rw [DigitBand.len, sub_sub_sub_cancel_right] at g
    exact (g.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)).exists
  obtain ⟨s,hs,e⟩ := eventually_iff_exists_mem.mp e
  choose! n hn using e
  refine ⟨fun i => Region.radius (n i), ?_⟩
  simp only [Resolved, onBand]
  rw [← (b.shows.restrict _).length_eq, ← (a.shows.restrict _).length_eq]
  simp only [Raw.length, FullBand.length, BandFamily.length, ← Scale.eval_sub]
  exact B.eval_eq_of_bound 1 (mem_of_superset hs (fun i hi => hn i hi))

namespace Grid.Coincidence

variable {J : α → Region}

structure Ray (s : Bool) (a b : ComplexBand B t Unit) : Prop where
  source : a.Maxwell
  tip : b.Maxwell
  edge : LocalEdge s a b

namespace Ray

variable (h : Ray s a b)
include h

omit [B.VanishingBatch] in
lemma pair : a.Local b := by cases s; exact h.edge.2.symm; exact h.edge.2

omit [B.VanishingBatch] in
lemma coldness : (cold s a b).Maxwell := by cases s; exact h.tip; exact h.source

omit [B.VanishingBatch] in
lemma hotness : (hot s a b).Maxwell := by cases s; exact h.source; exact h.tip

omit h [B.VanishingBatch] in
lemma align (r : a.Resolved b J) (s : Bool) :
    (cold s a b).Resolved (hot s a b) J := by cases s; exact r.symm; exact r

lemma sq (r : a.Resolved b J) : (a.onBand J).sq (b.onBand J) = a.sq b :=
  (align r s).sq
    (by cases s; exact ⟨h.edge.1, le_rfl⟩; exact ⟨le_rfl, h.edge.1⟩)
    (by cases s; exact ⟨le_rfl, h.edge.1⟩; exact ⟨h.edge.1, le_rfl⟩) h.pair

lemma within (ledger : FullBand.Ledger.{0}) {p} (hp : Bounded B.U p) :
    curve s a b p ∈ Set.Icc ((cold s a b).twins (cold s a b)) ((hot s a b).twins (hot s a b)) := by
  rw [← fixed ledger h.coldness hp, ← fixed ledger h.hotness hp]
  exact ⟨(FullBand.wire_le_wire (uses_upper p)).mpr (FullBand.twins_mono le_rfl h.edge.1),
    (FullBand.wire_le_wire (uses_upper p)).mpr (FullBand.twins_mono h.edge.1 le_rfl)⟩

lemma first (ledger : FullBand.Ledger.{0}) :
    curve s a b 0 = ((hot s a b).twins (cold s a b)).wire (fun _ => frame) :=
  at_zero ledger h.coldness h.edge.1

lemma second (ledger : FullBand.Ledger.{0}) :
    curve s a b 1 = ((cold s a b).twins (hot s a b)).wire (fun _ => frame) :=
  at_one ledger h.coldness h.edge.1

variable {c : ComplexBand B t Unit}

lemma center (ledger : FullBand.Ledger.{0}) (pr : Prices) (g : Ray s a c) :
    (curve s a b 0).sq (curve s a c 1) = a.sq b + a.sq c := by
  rw [h.first ledger, g.second ledger, FullBand.sq_wire (.of_forall fun _ => pr.basis.unit),
    FullBand.sq_twins]
  rw [FullBand.sq_comm a b]
  cases s
  · exact add_comm _ _
  · rfl

omit h in
private lemma frame_onBand (pr : Prices) (a b : ComplexBand B t Bool) :
    ((a.wire (fun _ => frame)).onBand J).sq ((b.wire (fun _ => frame)).onBand J) =
      (a.onBand J).sq (b.onBand J) := by
  rw [FullBand.wire_eq_label, FullBand.wire_eq_label, FullBand.label_eq_act, FullBand.label_eq_act]
  have price : ∀ᶠ _ in (B.U : Filter α), Margin (realify ((frame⁻¹).transpose)) 0 :=
    .of_forall fun _ => pr.basis.labels
  have u := FullBand.smith_sq price a b J
  have d := FullBand.sq_act_onBand_le price a b J
  have same : (fun i => (J i).widen 0) = J := by ext <;> simp
  have e (x y : ComplexBand B t Bool) := congrArg (fun K => (x.onBand K).sq (y.onBand K)) same
  exact le_antisymm (u.trans_eq (e a b)) (d.trans_eq (e _ _))

lemma restricted (ledger : FullBand.Ledger.{0}) (pr : Prices) (g : Ray s a c)
    (r : a.Resolved b J) (q : a.Resolved c J) :
    ((curve s a b 0).onBand J).sq ((curve s a c 1).onBand J) = a.sq b + a.sq c := by
  rw [h.first ledger, g.second ledger, frame_onBand pr, FullBand.onBand_sq_twins,
    ← h.sq r, ← g.sq q, Obj.sq_comm (a.onBand J) (b.onBand J)]
  cases s
  · exact add_comm _ _
  · rfl

end Ray
end Grid.Coincidence

end OAI.NumberTheory.Transcendence.PeriodBounds
