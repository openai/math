module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Clipping
import OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Projection
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Root

/-!
# The joint return projector

Starting at reference r fixed in square by return steps T, we
correct each T-step back into the normal class. Correction
preserves D contraction by softness. The CAT space of objects here
allows common fixed point projection as a joint limit of the terms in
corrected T and chords. Though possibly not complete, the orbits are
D bounded so have complete closures.

Consequences used in grid-building: preservation of stable relations,
order preservation/D contraction, and lattice stability of fixed points.
-/

public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

variable {A : Type*} {T : A → LimitState B X → LimitState B X} {r : LimitState B X}
open Recurrence

theorem Here.normal₂ (h : Here r x) (k : Here r y) : Normal x y :=
  h.normal.symm.trans k.normal

theorem Here.inf (h : Here r x) (k : Here r y) : Here r (x ⊓ y) :=
  ⟨h.band.inf k.band, h.normal.inf k.normal⟩

theorem Here.sup (h : Here r x) (k : Here r y) : Here r (x ⊔ y) :=
  ⟨h.band.sup k.band, h.normal.sup k.normal⟩

theorem Nice.seed_fixed (h : Nice T r) : Fixed T r r :=
  ⟨⟨h.band,.refl r⟩, h.seed⟩

theorem Nice.loc (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    Local (T a x) (T a y) :=
  ⟨(hx.normal₂ hy).finite.imp fun _ => (h.D_le a hx.band hy.band).trans,
    (hx.normal₂ hy).finite'.imp fun _ => (h.D_le a hy.band hx.band).trans⟩

theorem eval_leaf : evalTree T r x .leaf = x := by simp [evalTree, Tree.run]

theorem eval_node (a) (t : Recurrence.Tree A) :
    evalTree T r x (.node a t) = turn T r a (evalTree T r x t) := by
  simp [evalTree, Tree.run]

theorem eval_chord (t u : Recurrence.Tree A) (s : I) :
    evalTree T r x (.chord t u s) = geo (evalTree T r x t) (evalTree T r x u) s := by
  simp [evalTree, Tree.run]

theorem Fixed.eval (hx : Fixed T r x) (t : Recurrence.Tree A) : evalTree T r x t = x := by
  induction t with
  | leaf => rw [eval_leaf]
  | node a t ih => rw [eval_node, ih, turn, hx.normal.normalize (hx.sq_turn a)]
  | chord _ _ _ ih ik => simp [eval_chord, ih, ik]

section
variable [CAT.UL.Free B.U]

private theorem nice (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) ∧ sq (T a x) (turn T r a x) = 0 := by
  obtain ⟨hb,hn,hs⟩ := normalize_band (h.loc a hx h.seed_fixed.toHere)
    (sq_backwards (h.seed a)) h.band (h.stays a hx.band)
  exact ⟨⟨hb,hn⟩,hs⟩

theorem Nice.turn_here (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) := (nice h a hx).1

theorem Nice.turn_zero (h : Nice T r) (a) (hx : Here r x) :
    sq (T a x) (turn T r a x) = 0 := (nice h a hx).2

theorem Nice.D_turn (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    D (turn T r a x) (turn T r a y) ≤ D x y :=
  (((h.turn_here a hx).normal₂ (h.turn_here a hy)).soft.dual_bound
    (h.turn_zero a hx) (h.turn_zero a hy)).trans (h.D_le a hx.band hy.band)

theorem Nice.eval_here (h : Nice T r) (hx : Here r x) (t : Recurrence.Tree A) :
    Here r (evalTree T r x t) := by
  induction t with
  | leaf => rwa [eval_leaf]
  | node a t ih => rw [eval_node]; exact h.turn_here a ih
  | chord _ _ _ ih ik => rw [eval_chord]; exact ih.geo ik _

theorem Nice.D_eval (h : Nice T r) (hx : Here r x) (hy : Here r y) (t : Recurrence.Tree A) :
    D (evalTree T r x t) (evalTree T r y t) ≤ D x y := by
  induction t with
  | leaf => rw [eval_leaf, eval_leaf]
  | node a t ih =>
    rw [eval_node, eval_node]
    exact (h.D_turn a (h.eval_here hx t) (h.eval_here hy t)).trans ih
  | chord _ _ s ih ik =>
    rw [eval_chord, eval_chord]
    refine (D_geo ..).trans ((add_le_add (mul_le_mul_of_nonneg_left ih ?_)
      (mul_le_mul_of_nonneg_left ik ?_)).trans (le_of_eq (by ring)))
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.one_minus_nonneg s)
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.nonneg s)

end

theorem Local.sq_finite (h : Local x y) : ∃ c : ℝ, sq x y ≤ ofR c := by
  obtain ⟨l,t,hx,hy⟩ := exists_band_pair x y
  obtain ⟨a,ha⟩ := h.finite
  obtain ⟨b,hb⟩ := h.finite'
  exact ⟨(t-l)*(a+b), (hx.sq_le hy).trans (by
    rw [map_mul, map_add]
    have h' : 0 ≤ t-l := sub_nonneg.mpr hx.ordered
    exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))⟩

private def span (x y : LimitState B X) := √(sq x y).toReal

private theorem Local.square (h : Local x y) : sq x y = ofR (span x y ^ 2) := by
  obtain ⟨a,ha⟩ := h.sq_finite
  have e : sq x y = ofR (sq x y).toReal :=
    trim_bounded ((map_zero _).trans_le (sq_ge_zero x y)) ha
  have he := (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
    (((map_zero _).trans_le (sq_ge_zero x y)).trans_eq e)
  rwa [span, Real.sq_sqrt he]

private theorem span_nn : 0 ≤ span x y := Real.sqrt_nonneg _

private theorem Local.root (h : Local x y) :
    StateFamily.distRoot x.rep y.rep = ofR (span x y) :=
  (StateFamily.distRoot_eq_iff _ _ span_nn).mpr h.square

private theorem span_tri (h : Local x y) (k : Local y z) :
    span x z ≤ span x y + span y z := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [map_add, ← (h.trans k).root, ← h.root, ← k.root]
  exact StateFamily.distRoot_triangle ..

theorem Local.replace_sq (h : Local x y) (hx : sq x u = 0) (hy : sq y v = 0) :
    sq x y = sq u v := by
  have same (x u : LimitState B X) (hx : sq x u = 0) (y : LimitState B X) :
      StateFamily.distRoot x.rep y.rep = StateFamily.distRoot u.rep y.rep := by
    have e : StateFamily.distRoot x.rep u.rep = 0 := (StateFamily.distRoot_eq_zero_iff ..).mpr hx
    refine le_antisymm ?_ ?_
    · simpa [e] using StateFamily.distRoot_triangle x.rep u.rep y.rep
    · rw [StateFamily.distRoot_comm] at e
      simpa [e] using StateFamily.distRoot_triangle u.rep x.rep y.rep
  have e := h.root
  rw [same x u hx, StateFamily.distRoot_comm, same y v hy, StateFamily.distRoot_comm] at e
  exact h.square.trans ((StateFamily.distRoot_eq_iff _ _ span_nn).mp e).symm

theorem Nice.sq_turn [CAT.UL.Free B.U] (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    sq (turn T r a x) (turn T r a y) ≤ sq x y := by
  rw [← (h.loc a hx hy).replace_sq (h.turn_zero a hx) (h.turn_zero a hy)]
  exact h.sq_le a hx.band hy.band (hx.normal₂ hy).toLocal

private structure Room (r : LimitState B X) where
  val : LimitState B X
  here : Here r val

private theorem Room.ext {d e : Room r} (h : d.val = e.val) : d = e := by
  cases d
  cases e
  congr

private local instance : MetricSpace (Room r) where
  dist d e := span d.val e.val
  dist_self d := by
    rw [span, sq_self, ← map_zero ofR, RealGerm.toReal_ofReal, Real.sqrt_zero]
  dist_comm d e := by rw [span, sq_comm]; rfl
  dist_triangle d e f := span_tri (d.here.normal₂ e.here).toLocal (e.here.normal₂ f.here).toLocal
  eq_of_dist_eq_zero {d e} h := by
    change span d.val e.val = 0 at h
    have n := d.here.normal₂ e.here
    exact Room.ext (n.eq (by simp [n.toLocal.square, h]))

private theorem metr (d e : Room r) :
    ofR (dist d e ^ 2) = sq d.val e.val :=
  (d.here.normal₂ e.here).toLocal.square.symm

private theorem metr_le (d e f g : Room r) :
    dist d e ≤ dist f g ↔ sq d.val e.val ≤ sq f.val g.val := by
  rw [← metr, ← metr, (algebraMap_strictMono _).le_iff_le,
    sq_le_sq₀ dist_nonneg dist_nonneg]

private def arc (d e : Room r) (t : I) : Room r :=
  ⟨_, d.here.geo e.here t⟩

private local instance : CAT.Space (Room r) where
  segment d e t := by
    refine ⟨arc d e t, fun f => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_⟩
    simp only [map_add, map_sub, map_mul, map_one, metr]
    exact sq_geo ..

private theorem chord_val (d e : Room r) (t : I) :
    (CAT.chord d e t).val = geo d.val e.val t := by
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  suffices h : arc d e t = CAT.chord d e t from congrArg Room.val h.symm
  apply CAT.eq_chord <;>
    refine le_of_sq_le_sq ((algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_) (by positivity) <;>
    rw [mul_pow, map_mul, metr, metr, map_pow]
  · exact (sq_geo_left ..).le
  · rw [map_sub, map_one]
    exact (sq_geo_right ..).le

private theorem sqsmall {d e : Room r} {ε : ℝ} (hε : 0 ≤ ε) :
    sq d.val e.val ≤ ofR ε ↔ dist d e ≤ √ε := by
  rw [← metr, (algebraMap_strictMono _).le_iff_le, Real.le_sqrt dist_nonneg hε]

private theorem conv {f : ℕ → Room r} {d : Room r} :
    Tendsto f atTop (𝓝 d) ↔ SqLim (fun n => (f n).val) d.val := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε he => (h _ (Real.sqrt_pos.mpr he)).mono fun _ hn =>
    (sqsmall he.le).mpr hn.le, fun h ε he => ?_⟩
  filter_upwards [h ((ε/2)^2) (by positivity)] with n hn
  refine ((sqsmall (by positivity)).mp hn).trans_lt ?_
  rw [Real.sqrt_sq (by positivity)]
  exact half_lt_self he

variable [CAT.UL.Free B.U]

private theorem complete (hr : Band 0 1 r) {s : Set (Room r)} {p q : ℝ}
    (h : ∀ d ∈ s, D r d.val ≤ ofR p ∧ D d.val r ≤ ofR q) :
    IsComplete (closure s) := by
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hd (n) : D r (f n).val.val ≤ ofR p ∧ D (f n).val.val r ≤ ofR q := by
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (f n).property
    have soft := (f n).val.here.normal
    exact ⟨soft.soft.lsc_real (.const _) (conv.mp hl) (fun i => (h _ (hu i)).1),
      soft.soft'.lsc_real (conv.mp hl) (.const _) (fun i => (h _ (hu i)).2)⟩
  obtain ⟨z, hz, hl⟩ := complete_here_sq hr (fun n => (f n).val.here.band) hd (by
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (Real.sqrt_pos.mpr he)
    exact ⟨N,fun _ hm _ hn => (sqsmall he.le).mpr (hN _ hm _ hn).le⟩)
  have hl' : Tendsto (fun n => (f n).val) atTop (𝓝 ⟨z,hz⟩) := conv.mpr hl
  exact ⟨⟨_,isClosed_closure.mem_of_tendsto hl'
    (Eventually.of_forall fun n => (f n).property)⟩, tendsto_subtype_rng.mpr hl'⟩

private def Nice.action (h : Nice T r) (a : A) (d : Room r) : Room r :=
  ⟨_, h.turn_here a d.here⟩

private theorem Nice.fixed (h : Nice T r) (d : Room r) :
    d ∈ Recurrence.fixed h.action ↔ Fixed T r d.val := by
  constructor
  · intro hd
    refine ⟨d.here,fun a => ?_⟩
    simpa only [show turn T r a d.val = d.val from congrArg Room.val (hd a)]
      using h.turn_zero a d.here
  · exact fun hd a => Room.ext (hd.normal.normalize (hd.sq_turn a))

private theorem Nice.run (h : Nice T r) (d : Room r) (t : Recurrence.Tree A) :
    (t.run h.action CAT.chord d).val = evalTree T r d.val t := by
  induction t with
  | leaf => rw [Tree.run, eval_leaf]
  | node a _ ih => rw [Tree.run, eval_node, ← ih]; rfl
  | chord _ _ _ ih ik => rw [Tree.run, eval_chord, chord_val, ih, ik]

private theorem Nice.stable (h : Nice T r) (d : Room r) :
    Stable h.action d where
  contract a e f := (metr_le ..).mpr (h.sq_turn a e.here f.here)
  nonempty := ⟨⟨_,h.seed_fixed.toHere⟩, (h.fixed _).mpr h.seed_fixed⟩
  complete := by
    obtain ⟨p,hp⟩ := d.here.normal.finite
    obtain ⟨q,hq⟩ := d.here.normal.finite'
    apply complete h.band (p := p) (q := q)
    rintro _ ⟨t, rfl⟩
    have h₁ := h.D_eval h.seed_fixed.toHere d.here t
    have h₂ := h.D_eval d.here h.seed_fixed.toHere t
    rw [h.seed_fixed.eval] at h₁ h₂
    rw [h.run]
    exact ⟨h₁.trans hp, h₂.trans hq⟩

private theorem Nice.projects_val (h : Nice T r) (d : Room r) :
    Projects T r d.val (CAT.project (Recurrence.fixed h.action) d).val := by
  have hd := (h.stable d).projects
  exact ⟨(h.fixed _).mp hd.mem, fun {z} hz => (metr_le _ _ _ ⟨_,hz.toHere⟩).mp
    (hd.dist_le ((h.fixed _).mpr hz))⟩

theorem Nice.projects (h : Nice T r) (hx : Here r x) :
    Projects T r x (project T r x) :=
  projects_of_exists ⟨_, h.projects_val ⟨x,hx⟩⟩

theorem Nice.project_fixed (h : Nice T r) (hx : Here r x) :
    Fixed T r (project T r x) := (h.projects hx).fixed

private theorem Nice.pval (h : Nice T r) (d : Room r) :
    (CAT.project (Recurrence.fixed h.action) d).val = project T r d.val := by
  have hp := h.projects d.here
  have hall := (h.stable d).projects
  exact congrArg Room.val
    (hall.unique ((h.fixed ⟨_,hp.fixed.toHere⟩).mpr hp.fixed)
      ((metr_le ..).mpr (hp.least ((h.fixed _).mp hall.mem)))).symm

theorem Nice.sq_project (h : Nice T r) (hx : Here r x) (hy : Here r y) :
    sq (project T r x) (project T r y) ≤ sq x y := by
  let d : Room r := ⟨x,hx⟩
  let e : Room r := ⟨y,hy⟩
  have hc := (h.stable d).projects.contract (h.stable e).projects
  rw [metr_le, h.pval, h.pval] at hc
  exact hc

theorem Nice.variance (h : Nice T r) (hx : Here r x) (hy : Fixed T r y) :
    sq x (project T r x) + sq (project T r x) y ≤ sq x y := by
  let d : Room r := ⟨x,hx⟩
  let e : Room r := ⟨y,hy.toHere⟩
  have hc := (algebraMap_strictMono (RealGerm B.U)).monotone
    ((h.stable d).projects.sq_le ((h.fixed e).mpr hy))
  rw [map_add, metr, metr, metr, h.pval] at hc
  exact hc

theorem Nice.project_eq (h : Nice T r) (hx : Fixed T r x) : project T r x = x :=
  ((h.project_fixed hx.toHere).toHere.normal₂ hx.toHere).eq (sq_backwards
    (le_antisymm (((h.projects hx.toHere).least hx).trans (sq_self x).le) (sq_ge_zero ..)))

section joint
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {s p : LimitState B Y} {S : A → LimitState B Y → LimitState B Y}

theorem Nice.approx (h : Nice T r) (g : Nice S s) (hx : Here r x) (hp : Here s p) :
    ∃ t : ℕ → Recurrence.Tree A,
      SqLim (fun n => evalTree T r x (t n)) (project T r x) ∧
      SqLim (fun n => evalTree S s p (t n)) (project S s p) := by
  obtain ⟨t,ht,hp⟩ := (h.stable ⟨_,hx⟩).approx (g.stable ⟨_,hp⟩)
  refine ⟨t, ?_, ?_⟩
  · simpa only [h.run, h.pval] using conv.mp ht
  · simpa only [g.run, g.pval] using conv.mp hp

theorem Nice.project_rel_here (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, Here r (u k)) → (∀ k : ℕ, Here s (v k)) → Here r a → Here s b →
      (∀ k, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, Here r a → Here s b → Here r c → Here s d →
      R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, Here r a → Here s b → R a b → R (turn T r j a) (turn S s j b))
    (hxp : R x p) :
    R (project T r x) (project S s p) := by
  obtain ⟨t,tx,tp⟩ := h.approx g hx hp
  have ev (u : Recurrence.Tree A) : R (evalTree T r x u) (evalTree S s p u) := by
    induction u with
    | leaf => rwa [eval_leaf, eval_leaf]
    | node _ _ ih =>
      rw [eval_node, eval_node]
      exact ht _ (h.eval_here hx _) (g.eval_here hp _) ih
    | chord _ _ _ ih ik =>
      rw [eval_chord, eval_chord]
      exact hg (h.eval_here hx _) (g.eval_here hp _) (h.eval_here hx _) (g.eval_here hp _) ih ik _
  exact hl (fun n => h.eval_here hx (t n)) (fun n => g.eval_here hp (t n))
    (h.project_fixed hx).toHere (g.project_fixed hp).toHere (fun n => ev _) tx tp

theorem Nice.project_rel (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, R a b → R (T j a) (S j b)) :
    R x p → R (project T r x) (project S s p) :=
  h.project_rel_here g R hx hp (fun _ _ _ _ => hl) (fun _ _ _ _ => hg)
    fun j _ _ ha hb hab => hl (fun _ => ht j hab) (.of_sq_zero (h.turn_zero _ ha))
      (.of_sq_zero (g.turn_zero _ hb))

end joint

theorem Nice.D_project (h : Nice T r) (hx : Here r x) (hy : Here r y) :
    D (project T r x) (project T r y) ≤ D x y := by
  obtain ⟨t,tx,ty⟩ := h.approx h hx hy
  exact ((h.project_fixed hx).toHere.normal₂ (h.project_fixed hy).toHere).soft.lsc_D tx ty
    fun _ => h.D_eval hx hy _

theorem Nice.project_mono (h : Nice T r) (hx : Here r x) (hy : Here r y) (hxy : x ≤ y) :
    project T r x ≤ project T r y :=
  le_def.mpr (le_antisymm ((h.D_project hx hy).trans (le_def.mp hxy).le) (D_nonneg ..))

theorem Nice.fixed_inf (h : Nice T r) (hx : Fixed T r x) (hy : Fixed T r y) :
    Fixed T r (x ⊓ y) := by
  have hz := hx.toHere.inf hy.toHere
  have hl := h.project_mono hz hx.toHere inf_le_left
  have hr := h.project_mono hz hy.toHere inf_le_right
  rw [h.project_eq hx] at hl
  rw [h.project_eq hy] at hr
  have hd := h.D_project hx.toHere hz
  rw [h.project_eq hx, D_of_le hl, D_of_le inf_le_left] at hd
  rw [← eq_of_length_le (le_inf hl hr) (by linarith)]
  exact h.project_fixed hz

theorem Nice.fixed_sup (h : Nice T r) (hx : Fixed T r x) (hy : Fixed T r y) :
    Fixed T r (x ⊔ y) := by
  have hz := hx.toHere.sup hy.toHere
  have hl := h.project_mono hx.toHere hz le_sup_left
  have hr := h.project_mono hy.toHere hz le_sup_right
  rw [h.project_eq hx] at hl
  rw [h.project_eq hy] at hr
  have hd := h.D_project hz hx.toHere
  rw [h.project_eq hx, D_of_le hl, D_of_le le_sup_left] at hd
  rw [eq_of_length_le (sup_le hl hr) (by linarith)]
  exact h.project_fixed hz

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
