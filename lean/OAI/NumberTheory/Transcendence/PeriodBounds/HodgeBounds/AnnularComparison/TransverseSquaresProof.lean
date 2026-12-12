module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseSquares
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.SimultaneousGeodesics
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.TensorIntertwining
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Producing transverse squares

First set up the operations on presentations and completions:
use Joint extension and CompatibleFactors. Adapts parts of PeriodBounds.OperatorBounds.Tensor,Greave
(and cf. Assembly Bare.vol_move), but extending to full presentations
for the main state. Then a new doubling trick with cubes and diagonals
to settle Pythagoras even in this case, including an anti-symmetry like
`parallelogram` in `Schanuel.Circuit.Center`.

## Outline of the geometry

For comparing x,a to y,b (x,y main; a,b external), define δ(x,y;a,b)
as deficit of squared distance from Pythagoras (possibly negative).
It is at most linear in external distance: exact Pythagoras at origin,
triangle inequality. So we'd win δ≤0 if we had a doubling step that
can increase external distance by √2 and at least double δ.

Such step when x = y: of aa-bb and ab-ba one does the job. This is
the CAT diagonal inequality for the square with corners
  xaa, xba, xbb, xab. Hence δ=0 here as we also have δ≥0
(one-sided inequality on calls). Now midpoint convexity gives a
parallelogram formula, i.e., swapping a and b negates δ for any x,y.
Thus δ(x,y;ab,ba)=0 by symmetry.

Now for general x,y, use the square with corners xaa, yba, ybb, xab.
Since the ab-ba diagonal and two edges have zero deficit, CAT gives
that aa-bb is a successful doubling step. So δ≤0 always; the parallelogram
formula then gives δ=0.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseComparison

open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι}
  {X Y Z : Safe C.mood}

/-! ## Furnishing append operations -/

private lemma install (C : PriceSystem ι) (v : CentroidCosts.JointClaim) : ∃ r : Rack C, Installed r := by
  have ex (X Y) (y : StrictComponent C Y) :
      ∃ f : StrictComponent C X → StrictComponent C (X ◇ Y), Fruit y → Isometry f ∧
        (∀ x (p : Scroll C.mood X.bulk X) (g : BoundedGenerator C.mood Y.bulk Y),
          x.val = p.lat C → y.val = g.scroll.lat C → (f x).val = (p.pack g.scroll).lat C) ∧
        ∀ (x : Hall C X) (z : Hall C Y), y = z.toStrictComponent → f x.toStrictComponent = (x ⊠ z).toStrictComponent := by
    by_cases h : Fruit y
    · obtain ⟨g, hg⟩ := h
      obtain ⟨f, iso, -, pack, ok⟩ := ((v.2 _ C).2.2.2 X Y g).extend (hg ▸ y.same)
      refine ⟨f, fun _ => ⟨iso, ?_, ?_⟩⟩
      · intro x p a hp ha
        rw [pack x p hp]
        simp only [Scroll.pack, Scroll.lat_rescale]
        rw [(Scroll.accurate_gen_right C p g).congr (Scroll.accurate_gen_right C p a)
          rfl (hg.symm.trans ha)]
      · rintro x z rfl
        exact ok x z hg
    · exact ⟨fun _ => courtO C _, fun hy => (h hy).elim⟩
  choose f hf using ex
  exact ⟨⟨fun x y => f _ _ y x⟩, fun x y p g hp hg => (hf _ _ y ⟨g,hg⟩).2.1 x p g hp hg,
    fun X _ _ hy => (hf X _ _ hy).1, fun x _ hy => (hf _ _ _ hy).2.2 x _ rfl⟩

namespace Installed

variable {r : Rack C} (i : Installed r)
include i

open OAI.Analysis Presentation

-- Compare PeriodBounds.OperatorBounds.Tensor raw_lip.
private lemma vertical (x : StrictComponent C X) {a b : StrictComponent C Y} (ha : Fruit a) (hb : Fruit b) :
    dist (r.put x a) (r.put x b) ≤ dist a b := by
  induction x using Zone.induction with
  | closed =>
    exact isClosed_le ((i.iso X ha).continuous.dist (i.iso X hb).continuous) continuous_const
  | valid x hx =>
    obtain ⟨p,hp⟩ := hx
    have aux {a b : StrictComponent C Y} (ha : Fruit a) (hb : Fruit b) (t : ℝ) :
        call (r.put x a) (r.put x b) t ≤ call a b t := by
      obtain ⟨g,hg⟩ := ha
      obtain ⟨j,hj⟩ := hb
      rw [← liftH_le (H := RealGerm C.ultra), Zone.liftH_call, Zone.liftH_call,
        i.pack x a p g hp.symm hg, i.pack x b p j hp.symm hj, hg, hj]
      simpa using Scroll.call_pack_le p g.scroll (Scroll.accurate_gen_right C p j) 0 t
    exact GHZ.dist_le_of_call (aux ha hb) (aux hb ha)

private lemma put {x : StrictComponent C X} {y : StrictComponent C Y} (hx : Fruit x) (hy : Fruit y) :
    Fruit (r.put x y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p.pack q, (i.pack _ _ _ _ hp hq).trans (Scroll.pack_briq p q)⟩

-- Compare PeriodBounds.OperatorBounds.MatrixPaths swap_bond.
private lemma swap {x : StrictComponent C X} {y : StrictComponent C Y} (hx : Fruit x) (hy : Fruit y) :
    AdmissibleGate.act C swapG (r.put x y) = r.put y x := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  apply Zone.ext
  rw [AdmissibleGate.val_act, i.pack _ _ _ _ hp hq, i.pack _ _ _ _ hq hp]
  exact Twist.move_perm_track C (.of_forall fun _ => PP.track_swap ..)

omit i in
private lemma hatch_vol (g : X ⇝ Y) (x : Ground C X) :
    vol (g.twist.move C x) = vol x := by
  let y := hallO C X
  have h := g.twist.vol_sub_move C x y.val
  rw [← Hall.val_run g y, ← Zone.liftH_vol, LatticeAction.vol_run, Zone.liftH_vol] at h
  exact sub_left_inj.mp h

variable (v : CentroidCosts.JointClaim)
include v

omit i in
private lemma isoTwist (g : Twist X Y) (h : g.Active C) :
    Isometry (g.act C h : StrictComponent C X → _) :=
  (((v.2 _ C).2.1 X Y g).act h _).2.2.1

omit i in
private lemma gate (g : X ⇝ Y) : Isometry (AdmissibleGate.act C g : StrictComponent C X → _) :=
  isoTwist v _ (g.active C)

-- Compare PeriodBounds.OperatorBounds.MatrixPaths assoc_bond; here after permutation
-- use volume plus one direction of monotonicity.
private lemma assoc (x : StrictComponent C X) {y : StrictComponent C Y} {z : StrictComponent C Z}
    (hy : Fruit y) (hz : Fruit z) :
    AdmissibleGate.act C assocG (r.put (r.put x y) z) = r.put x (r.put y z) := by
  induction x using Zone.induction with
  | closed =>
    exact isClosed_eq
      ((gate v _).continuous.comp ((i.iso _ hz).continuous.comp (i.iso _ hy).continuous))
      (i.iso _ (i.put hy hz)).continuous
  | valid x hx =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hz
    have e := Scroll.pack_briq (C := C) a b
    apply Zone.ext
    rw [AdmissibleGate.val_act, i.pack _ _ _ _ (i.pack _ _ _ _ hp.symm ha) hb,
      i.pack _ _ _ _ hp.symm ((i.pack _ _ _ _ ha hb).trans e)]
    symm
    apply eq_of_le_of_vol
    · apply le_of_le_of_eq (b := (p.pack (a.scroll.pack b.scroll)).lat C)
      · rw [Scroll.pack, Scroll.pack, Scroll.lat_rescale, Scroll.lat_rescale]
        exact AmbientLattice.rescale_mono
          ((Scroll.accurate_gen_right C p (a.pack b)).mono le_rfl e.ge) _
      · exact (Twist.move_perm_track C (.of_forall fun _ => PP.track_assoc ..)).symm
    · rw [hatch_vol, (Scroll.accurate_gen_right C _ b).vol_pack,
        (Scroll.accurate_gen_right C p a).vol_pack,
        (Scroll.accurate_gen_right C p (a.pack b)).vol_pack,
        ← e, (Scroll.accurate_gen_right C a.scroll b).vol_pack, add_assoc]

-- par lemmas adapt PeriodBounds.OperatorBounds.MatrixPaths par_valid_le and neighbors.
variable {W : Safe C.mood}

omit v in
private lemma par_le (g : Twist X Y) (k : Twist Z W)
    {x : StrictComponent C X} {y : StrictComponent C Y} {z : StrictComponent C Z} {w : StrictComponent C W}
    (hx : x.val.Valid .strict) (hy : y.val.Valid .strict)
    (hz : Fruit z) (hw : Fruit w)
    (e : g.move C x.val = y.val) (f : k.move C z.val = w.val) :
    (g.par k).move C (r.put x z).val ≤ (r.put y w).val := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨a,ha⟩ := hy
  obtain ⟨q,hq⟩ := hz
  obtain ⟨b,hb⟩ := hw
  let p' := p.rescale (Pace.fits_of_eq g.bulk_eq)
  let q' := q.rescale (Pace.fits_of_eq k.bulk_eq)
  rw [i.pack _ _ _ _ hp.symm hq, i.pack _ _ _ _ ha.symm hb,
    Twist.move, AmbientLattice.push_le, ← Scroll.lat_rescale]
  let h := Pace.fits_of_eq (P := C.toPace) (Y.toReg.bulk_prod W).symm
  change AmbientLattice.Arrow (((p'.prod q'.scroll).rescale h).lat C) ((Scroll.rescale _ h).lat C) _
  rw [Scroll.lat_rescale, Scroll.lat_rescale]
  apply AmbientLattice.Arrow.rescale
  apply (Scroll.accurate_gen_right C p' q').arrow (M := g.mat) (N := k.mat)
  · rw [ha, ← e, Scroll.lat_rescale, hp]
    exact AmbientLattice.arrow_push ..
  · rw [← hb, ← f, show q'.scroll = q.scroll.rescale _ from rfl, Scroll.lat_rescale, ← hq]
    exact AmbientLattice.arrow_push ..

private lemma par (g : Twist X Y) (k : Twist Z W)
    (h : g.Active C) (hk : k.Active C) (x : StrictComponent C X)
    {z : StrictComponent C Z} {w : StrictComponent C W} (hz : Fruit z) (hw : Fruit w)
    (f : k.move C z.val = w.val) :
    (g.par k).act C (h.par hk) (r.put x z) = r.put (g.act C h x) w := by
  induction x using Zone.induction with
  | closed =>
    exact isClosed_eq ((isoTwist v _ _).continuous.comp (i.iso _ hz).continuous)
      ((i.iso _ hw).continuous.comp (isoTwist v _ _).continuous)
  | valid x hx =>
    have hy : (g.act C h x).val.Valid .strict := AmbientLattice.Valid.move hx g
    apply Zone.ext
    rw [Twist.val_act]
    refine (i.par_le g k hx hy hz hw rfl f).antisymm ?_
    rw [← (g.par k).inv.move_le_move, Twist.move_inv_move]
    exact i.par_le g.inv k.inv hy hx hw hz (Twist.move_inv_move ..)
      (by rw [← f, Twist.move_inv_move])

omit i v in
private lemma step (g : X ⇝ Y) (k : Y ⇝ Z) (x : StrictComponent C X) :
    AdmissibleGate.act C (g ⨟ k) x = AdmissibleGate.act C k (AdmissibleGate.act C g x) :=
  Zone.ext (Twist.move_seq C g.twist k.twist _)

private lemma wake (x : StrictComponent C X) {y : StrictComponent C Y} {z : StrictComponent C Z}
    (hy : Fruit y) (hz : Fruit z) :
    AdmissibleGate.act C wakeG (r.put (r.put x y) z) = r.put (r.put x z) y := by
  let s : Y ◇ Z ⇝ Z ◇ Y := swapG
  have e := congrArg Zone.val (i.swap hy hz)
  have e' : AdmissibleGate.act C (idG ⨷ swapG) (r.put x (r.put y z)) = r.put x (r.put z y) := by
    refine (i.par v _ _ (Twist.active_ident C _) (s.active C) x
      (i.put hy hz) (i.put hz hy) e).trans (congrArg (fun t => r.put t _) ?_)
    exact Zone.ext (Twist.move_ident C _)
  rw [wakeG, step, step, i.assoc v x hy hz, e', ← i.assoc v x hz hy]
  exact Zone.ext (Twist.move_inv_move C ((assocG : (X ◇ Z) ◇ Y ⇝ _).twist) _)

private theorem garden : Garden r where
  toInstalled := i
  vertical := i.vertical
  put := i.put
  twist g h x _ hy := ⟨_, i.par v g _ h (Twist.active_ident C _) x hy hy (Twist.move_ident C _)⟩
  assoc := i.assoc v
  wake := i.wake v
  gate := gate v

end Installed

/-! ## Distance and the doubling trick -/

namespace Garden
open CAT

private def error (r : Rack C) (x y : StrictComponent C X) (a b : Hall C Y) : ℝ :=
  dist x y ^ 2 + dist a b ^ 2 - dist (r.put x a.toStrictComponent) (r.put y b.toStrictComponent) ^ 2

private def Upper (r : Rack C) (x y : StrictComponent C X) (k : ℝ) : Prop :=
  ∀ ⦃Y⦄ ⦃a b : Hall C Y⦄, Fruit a.toStrictComponent → Fruit b.toStrictComponent → Balanced a b →
    error r x y a b ≤ k * (dist a b + 1)

variable {r : Rack C} (g : Garden r) (x y : StrictComponent C X) {a b : Hall C Y}
include g

private lemma crude : ∃ k, 0 ≤ k ∧ Upper r x y k := by
  let o := hallO C X
  let t := dist o.toStrictComponent x + dist y o.toStrictComponent
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨dist x y ^ 2 + 2 * t, by positivity, ?_⟩
  intro Y a b ha hb _
  have h := dist_triangle4 (r.put o.toStrictComponent a.toStrictComponent) (r.put x a.toStrictComponent)
    (r.put y b.toStrictComponent) (r.put o.toStrictComponent b.toStrictComponent)
  rw [(g.iso X ha).dist_eq, (g.iso X hb).dist_eq, g.hall _ ha, g.hall _ hb,
    Zone.isometry_toCourt.dist_eq, dist_pack_left] at h
  unfold error t
  unfold t at ht
  linear_combination 2 * dist a b * h +
    sq_nonneg (dist a b - dist (r.put x a.toStrictComponent) (r.put y b.toStrictComponent)) +
    dist x y ^ 2 * dist_nonneg (x := a) (y := b) + 2 * ht

private lemma both (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) :
    Fruit (a ⊠ b).toStrictComponent := by
  rw [← g.hall a hb]
  exact g.put ha hb

open Filter _root_.Topology in
private lemma bootstrap
    (step : ∀ ⦃Y⦄ ⦃a b : Hall C Y⦄, Fruit a.toStrictComponent → Fruit b.toStrictComponent → Balanced a b →
      2 * error r x y a b ≤ error r x y (a ⊠ a) (b ⊠ b) ⊔ error r x y (a ⊠ b) (b ⊠ a))
    (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    error r x y a b ≤ 0 := by
  obtain ⟨k,hk,h0⟩ := g.crude x y
  have up (n : ℕ) : Upper r x y ((3/4)^n*k) := by
    induction n with
    | zero => rwa [pow_zero, one_mul]
    | succ n ih =>
      intro Y' p q hp hq hpq
      rw [pow_succ]
      have tighten (d : ℝ) (hd : d^2 = dist p q ^ 2 + dist p q ^ 2) :
          (3/4)^n*k*(d+1) ≤ 2*((3/4)^n*(3/4)*k*(dist p q+1)) := by
        have hsq : d ≤ 3/2 * dist p q := by
          refine le_of_sq_le_sq ?_ (by positivity)
          linear_combination hd + (sq_nonneg (dist p q)) / 4
        have hs : d + 1 ≤ 3/2 * (dist p q + 1) := by linear_combination hsq
        linear_combination (3/4)^n*k*hs
      refine (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
        ((step hp hq hpq).trans (sup_le ?_ ?_))
      · exact (ih (g.both hp hp) (g.both hq hq) (hpq.pack hpq)).trans
          (tighten _ (hpq.sq_pack_right p q))
      · exact (ih (g.both hp hq) (g.both hq hp) (hpq.pack hpq.symm)).trans
          (tighten _ (by rw [hpq.symm.sq_pack_right, dist_comm q p]))
  have lim : Tendsto (fun n : ℕ => (3/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul] using
    ge_of_tendsto' ((lim.mul_const k).mul_const (dist a b + 1)) fun n => up n ha hb h

private lemma double {c d : Hall C Y} (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent)
    (hc : Fruit c.toStrictComponent) (hd : Fruit d.toStrictComponent) :
    dist (r.put x (a ⊠ b).toStrictComponent) (r.put y (c ⊠ d).toStrictComponent) =
    dist (r.put (r.put x a.toStrictComponent) b.toStrictComponent) (r.put (r.put y c.toStrictComponent) d.toStrictComponent) := by
  rw [← g.hall a hb, ← g.hall c hd, ← g.assoc x ha hb, ← g.assoc y hc hd,
    (g.gate _).dist_eq]

private lemma perm {c d : Hall C Y} (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent)
    (hc : Fruit c.toStrictComponent) (hd : Fruit d.toStrictComponent) :
    dist (r.put (r.put x a.toStrictComponent) b.toStrictComponent) (r.put (r.put y c.toStrictComponent) d.toStrictComponent) =
    dist (r.put (r.put x b.toStrictComponent) a.toStrictComponent) (r.put (r.put y d.toStrictComponent) c.toStrictComponent) := by
  rw [← g.wake x ha hb, ← g.wake y hc hd, (g.gate _).dist_eq]

-- Straight out of PeriodRelations CAT; compare Circuit/Center.parallelogram.
omit g in
private lemma cat4 (p q r s : StrictComponent C X) :
    dist p r ^ 2 + dist s q ^ 2 ≤ dist p q ^ 2 + dist s r ^ 2 +
      dist p s ^ 2 + dist q r ^ 2 := by
  have h := (sq_nonneg _).trans (cn_joint p q r s halfTime)
  rw [coe_halfTime, cross, dist_comm r s, dist_comm q s] at h
  linear_combination 4 * h

private lemma cube (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    2 * error r x y a b + error r x x a b + error r y y a b ≤
      error r x y (a ⊠ a) (b ⊠ b) + error r x y (a ⊠ b) (b ⊠ a) := by
  have k := cat4 (r.put (r.put x a.toStrictComponent) a.toStrictComponent) (r.put (r.put y b.toStrictComponent) a.toStrictComponent)
    (r.put (r.put y b.toStrictComponent) b.toStrictComponent) (r.put (r.put x a.toStrictComponent) b.toStrictComponent)
  rw [g.perm x x ha ha ha hb, g.perm y y hb ha hb hb] at k
  simp only [(g.iso _ ha).dist_eq, (g.iso _ hb).dist_eq] at k
  unfold error
  rw [dist_self, dist_self, g.double x y ha ha hb hb, g.double x y ha hb hb ha,
    h.sq_pack_right, h.symm.sq_pack_right, dist_comm b a]
  linear_combination k

private lemma vertical_zero (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    error r x x a b = 0 := by
  apply le_antisymm
  · refine g.bootstrap x x ?_ ha hb h
    intro Y' a b ha hb h
    have k := g.cube x x ha hb h
    apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp
    rw [two_mul, two_mul (max _ _)]
    rw [add_assoc, ← two_mul] at k
    exact k.trans (add_le_add le_sup_left le_sup_right)
  · have k := g.vertical x ha hb
    rw [Zone.isometry_toCourt.dist_eq] at k
    simpa [error] using pow_le_pow_left₀ dist_nonneg k 2

-- Adapts Circuit/Center.parallelogram.
private lemma anti (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    error r x y a b + error r x y b a = 0 := by
  have vert (p : StrictComponent C X) : dist (r.put p a.toStrictComponent) (r.put p b.toStrictComponent) ^ 2 =
      dist a b ^ 2 := by
    simpa using (sub_eq_zero.mp (g.vertical_zero p ha hb h)).symm
  rw [error, error, dist_comm b a]
  apply le_antisymm
  · have k := cn_joint (r.put x a.toStrictComponent) (r.put x b.toStrictComponent)
      (r.put y a.toStrictComponent) (r.put y b.toStrictComponent) halfTime
    rw [← (g.iso _ ha).map_chord, ← (g.iso _ hb).map_chord, coe_halfTime,
      cross, vert, vert, vert, (g.iso _ ha).dist_eq, (g.iso _ hb).dist_eq] at k
    linear_combination 4 * k
  · have k := cat4 (r.put x a.toStrictComponent) (r.put y a.toStrictComponent)
      (r.put y b.toStrictComponent) (r.put x b.toStrictComponent)
    rw [vert, vert, (g.iso _ ha).dist_eq, (g.iso _ hb).dist_eq] at k
    linear_combination k

private lemma nonpos (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    error r x y a b ≤ 0 := by
  refine g.bootstrap x y ?_ ha hb h
  intro Y' a b ha hb h
  have sym : error r x y (a ⊠ b) (b ⊠ a) = error r x y (b ⊠ a) (a ⊠ b) := by
    rw [error, error, dist_comm (a ⊠ b),
      g.double x y ha hb hb ha, g.double x y hb ha ha hb, g.perm x y ha hb hb ha]
  have opp := g.anti x y (g.both ha hb) (g.both hb ha) (h.pack h.symm)
  have k := g.cube x y ha hb h
  rw [g.vertical_zero x ha hb h, g.vertical_zero y ha hb h] at k
  refine le_max_of_le_left ?_
  linear_combination k + (sym + opp) / 2

private lemma pyth (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    dist (r.put x a.toStrictComponent) (r.put y b.toStrictComponent) ^ 2 =
    dist x y ^ 2 + dist a b ^ 2 := by
  have z : error r x y a b = 0 := by
    refine (g.nonpos x y ha hb h).antisymm ?_
    linear_combination g.nonpos x y hb ha h.symm - g.anti x y ha hb h
  exact (sub_eq_zero.mp z).symm

private theorem harvest : Harvest r where
  toGarden := g
  pyth := g.pyth
  screen X _ p h hp := by
    refine ⟨⟨_, _, dist_nonneg, ?_⟩, rfl, rfl⟩
    intro x y t s
    refine (g.pyth x y (hp _ t.prop) (hp _ s.prop) (h.balanced t.prop s.prop)).trans ?_
    rw [h.dist_eq t.prop s.prop, mul_pow, sq_abs]
    rfl

end Garden

omit [OperatorBounds] in
theorem Claim.of_prerequisites (v : CentroidCosts.JointClaim) : Claim := by
  refine ⟨v.1, ?_⟩
  intro k ι C
  obtain ⟨r,i⟩ := install C v
  exact ⟨r,(i.garden v).harvest⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseComparison
