module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Batch
import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Hardware allocation

Joining batches across jobs, verifying size bounds and the hiring contract.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Analysis.Langlands

open Rates Real Finset

variable {g : Bounds} {m : Micro} {w : Stock m} {Leg α J C : Type}
  {c : ClockData Leg} {tag : w.Leaf → α} {o : Orders c α J C}

namespace Piece
variable {j : J} (e : Piece g tag o j)

lemma on {i : C} (h : e.color = some i) : e.z.lit = true := by
  simp [e.lit, h]

def group (r : ((o.job j).t g).Row) : Option C :=
  if e.z.mark r then e.color else none

lemma group_eq_some (r : ((o.job j).t g).Row) (i : C) :
    e.group r = some i ↔ e.color = some i ∧ e.z.mark r = true := by
  unfold group; split <;> simp [*]

lemma group_eq_none (r : ((o.job j).t g).Row) :
    e.group r = none ↔ e.z.mark r ≠ true := by
  unfold group
  split
  · rename_i hr
    have := ((e.z.mark_iff r).mp hr).1
    rw [e.lit] at this
    simp [hr, Option.isSome_iff_ne_none.mp this]
  · simp [*]

def rate : PosReal :=
  ⟨e.wt / (m.M^2 * m.workerAmp), by have := e.pos; positivity⟩

lemma wt_eq : m.M^2 * e.rate * m.workerAmp = e.wt := by
  have := m.M_pos
  have := m.workerAmp_pos
  change m.M^2 * (e.wt / _) * m.workerAmp = _
  field_simp

end Piece

variable [Fintype Leg] [Fintype J] [Fintype C] [DecidableEq C]

structure Roster (g : Bounds) (tag : w.Leaf → α) (o : Orders c α J C) where
  batch (j) : Batch g tag o j
  valid : o.Valid g.b g.q g.B tag
  budget : Budget m g.s

namespace Roster

variable (a : Roster g tag o)

abbrev Packet := Σ j, (a.batch j).Item

def e (b : a.Packet) : Piece g tag o b.1 := (a.batch b.1).e b.2

abbrev r : Rig c w C where
  R := {
    Packet := a.Packet
    decPacket := Classical.typeDecidableEq _
    Row := fun b => ((o.job b.1).t g).Row
    summand := fun b => (o.job b.1).summand
    rate := fun b => (a.e b).rate
  }
  hire := {
    leaf := fun j => (a.e j.1).leaf j.2.2
    variant := fun j => (o.job j.1.1).variant j.2.2
    recut := fun j => ⟨_, (a.e j.1).shifts j.2.1⟩
  }
  level j := (a.e j.1).z.stripe j.2
  group j := (a.e j.1).group j.2

lemma dock (j : a.r.R.Slot) :
    a.r.dock tag j = (o.job j.1.1).dock j.2.2 := by
  exact congrArg (fun t => Dock.mk _ t _) ((a.e j.1).at_leaf _)

/-- No cast: the summand does not depend on tag. -/
lemma film {h : Chassis c} (X : Library α h g.p) (j : a.r.R.Slot) :
    a.r.film tag X j =
      ((o.job j.1.1).view X j.2.2).shift ((a.e j.1).z.recut j.2.1) := by
  let f (t : α) : Traj g.p (h.Ax (o.job j.1.1).summand) :=
    (X ⟨(o.job j.1.1).summand, t, (o.job j.1.1).variant j.2.2⟩).shift
      ((a.e j.1).z.recut j.2.1)
  exact congrArg f ((a.e j.1).at_leaf j.2.2)

lemma wt (b : a.Packet) : a.r.R.wt m b = (a.e b).wt := (a.e b).wt_eq

lemma sum_packet (f : J → ℝ) :
    ∑ b : a.Packet, a.r.R.wt m b * exp (-(a.e b).z.root) * f b.1 =
      ∑ j, (o.job j).width * f j := by
  simp_rw [a.wt]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  simp only [e, ← sum_mul, Batch.total]

lemma total : a.r.R.total m ≤ cap g.s := by
  rw [Reel.total, Fintype.sum_sigma]
  have count b : ∑ i : a.r.R.Row b, a.r.R.wt m b =
      a.r.R.wt m b * Fintype.card (a.r.R.Row b) := by simp [mul_comm]
  calc
    _ ≤ ∑ b : a.Packet, a.r.R.wt m b * exp (-(a.e b).z.root) * (g.shadow^2) := by
      refine sum_le_sum fun b _ => ?_
      rw [count, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_neg, le_inv_mul_iff₀ (by positivity), sq]
      exact mul_le_mul ((exp_le_exp.mpr (a.e b).z.inRange.2).trans g.delay)
        (g.size ..) (by positivity) (by positivity)
    _ ≤ cap g.s := by
      rw [sum_packet a (fun _ => g.shadow^2), ← sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right a.valid.sum (by positivity))
      growth [g.slack]

/-- Packet mass from lit roots only. -/
def mass (i : C) :=
  ∑ b : a.Packet, if (a.e b).color = some i then a.r.R.wt m b else 0

private lemma parts (i : C) (f : a.r.R.Slot → ℝ) :
    ∑ j : a.r.g.Part (some i), f j.val =
      ∑ b : a.Packet, (if (a.e b).color = some i then
        ∑ r, (if (a.e b).z.mark r then f ⟨b, r⟩ else 0) else 0) := by
  have h : ∑ j : a.r.g.Part (some i), f j.val =
      ∑ j, if a.r.group j = some i then f j else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp; intro; rfl) f).symm
  rw [h, Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun r _ => ?_
  change (if (a.e b).group r = some i then _ else _) = _
  simp only [Piece.group_eq_some, ite_and]

lemma group_mass (i : C) : a.r.mass i = (2*g.b+1:ℝ) * a.mass i := by
  rw [Rig.mass, Reel.Groups.mass, mass, mul_sum]
  rw [a.parts i (fun j => a.r.R.wt m j.1)]
  refine sum_congr rfl fun b _ => ?_
  split
  · exact (a.e b).z.mark_sum ((a.e b).on ‹_›) (a.r.R.wt m b)
  · rw [mul_zero]

lemma group_tip (i : C) : a.r.tipMass i = a.mass i := by
  rw [Rig.tipMass, mass, a.parts i (fun j => if a.r.level j=0 then a.r.R.wt m j.1 else 0)]
  refine sum_congr rfl fun b _ => ?_
  split
  · exact (a.e b).z.first_sum ((a.e b).on ‹_›) (a.r.R.wt m b)
  · rfl

lemma pool_bound (i : C) :
    (o.job (o.focus i)).width / (100 * Fintype.card C) ≤ a.mass i := by
  rw [mass, Fintype.sum_sigma]
  apply le_trans _ (single_le_sum (fun j _ => sum_nonneg (by intros; positivity))
    (mem_univ (o.focus i)))
  simp_rw [a.wt]
  exact (a.batch _).tip i rfl

lemma lower_mass (i : C) : (g.B^3)⁻¹ ≤ a.mass i := by
  have : Nonempty C := ⟨i⟩
  apply le_trans _ (a.pool_bound i)
  apply le_trans _ (div_le_div_of_nonneg_right (a.valid.focus i).2.2 (by positivity))
  have : 0 < (Fintype.card C : ℝ) := by positivity
  growth [g.slack, this, a.valid.count]

lemma mass_enough (i : C) : a.mass i ≤ a.r.mass i := by
  rw [group_mass]
  apply le_mul_of_one_le_left _ (by simp)
  exact le_trans (by positivity) (a.lower_mass i)

private lemma sum_by_lane (f : a.r.R.Slot → ℝ) :
    ∑ i, f i = ∑ j, ∑ l : Lane (o.job j).pair, ∑ b : (a.batch j).Item, ∑ x,
      f ⟨⟨j, b⟩, (x, l)⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  symm
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (Fintype.sum_prod_type_right (fun y => f ⟨⟨j, b⟩, y⟩)).symm

private lemma usage (k : w.Leaf) (row : c.WorkerRow m) :
    let d : Dock c α := ⟨row.2.1, tag k, row.1⟩
    m.M^2 * a.r.hire.usage k row * m.workerAmp ≤
      share c tag k * (1+g.B⁻¹) * Yields m row.2.2.val * (∑ j, (o.job j).debit g.b g.q d) := by
  classical
  intro d
  rw [Hire.usage, mul_sum, sum_mul, sum_by_lane, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Job.debit, mul_sum]
  refine sum_le_sum fun l _ => ?_
  let cost b x :=
    let e := (a.batch j).e b
    if e.leaf l = k ∧ e.z.recut x = row.2.2.val then e.wt else 0
  apply le_trans (b := if (o.job j).dock l = d then ∑ b, ∑ x, cost b x else 0)
  · simp only [ite_sum_zero]
    refine sum_le_sum fun b _ => sum_le_sum fun x _ => ?_
    let i : a.r.R.Slot := ⟨⟨j, b⟩, (x, l)⟩
    split
    · rename_i h
      have hd : (o.job j).dock l = d := by
        refine (a.dock i).symm.trans ?_
        change (⟨(a.r.hire.row i).2.1, tag (a.r.hire.leaf i), (a.r.hire.row i).1⟩ : Dock c α) = d
        rw [show a.r.hire.row i = _ from h.2, show a.r.hire.leaf i = _ from h.1]
      rw [ite_eq_left hd]
      dsimp only [cost]
      rw [ite_eq_left ⟨h.1, congrArg (fun r : c.WorkerRow m => r.2.2.val) h.2⟩]
      exact (a.wt i.1).le
    · rw [mul_zero, zero_mul]
      dsimp only [cost]; positivity
  · split
    · exact (a.batch j).supply l k row.2.2.val
    · rw [mul_zero]

lemma hire : a.r.hire.Fits := by
  intro k row
  let d : Dock c α := ⟨row.2.1, tag k, row.1⟩
  apply le_of_mul_le_mul_left _ (show 0 < m.M^2 by positivity)
  apply le_trans _ (m.le_wt (c.workerW_pos ..))
  rw [ClockData.workerW, le_div_iff₀ (by positivity)]
  refine (a.usage k row).trans ?_
  rw [mul_assoc (c.variantWidth ..), ← share_mul c tag k, mul_right_comm _ (Yields ..),
    mul_assoc (share ..) _ (∑ j, (o.job j).debit _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.valid.capacity d) (by positivity)) (by positivity)

lemma fit : a.r.R.Fit m g.s a.r.level a.r.g := by
  refine ⟨a.budget, ?_, a.total, fun i => (a.e i.1).z.stripe_bound _, ?_, ?_⟩
  · intro b
    exact (g.size ..).trans (by growth [g.slack])
  · exact a.valid.count.trans (by growth [g.slack])
  · intro i
    apply le_trans _ (a.mass_enough i)
    exact le_trans (by growth [g.slack]) (a.lower_mass i)

lemma layout : a.r.Layout tag o g.b g.q g.R g.s := by
  refine ⟨a.fit, a.hire, fun i => ((a.e i.1).z.recut_mem _).2, ?_, ?_,
    fun i => (a.pool_bound i).trans (a.mass_enough i), ?_⟩
  · intro j i hi
    let p := a.e j.1
    obtain ⟨hc, hr⟩ := (p.group_eq_some j.2 i).mp hi
    refine ⟨?_, p.z.recut_mark hr, (p.z.mark_iff_stripe _).mp hr⟩
    rw [a.dock, ←p.focus i hc]
    exact congrArg _ (MeterTree.lane_eq (T := (o.job j.1.1).t g)
      (p.z.lit_ok (p.on hc)).1 j.2.2)
  · intro j h
    let p := a.e j.1
    exact not_le.mp <| mt (p.z.mark_iff_stripe _).mpr ((p.group_eq_none _).mp h)
  · intro i
    rw [group_tip, group_mass]

end Roster

open Filter in
lemma api_of_roster
    (H : ∀ {g : Bounds} {m : Micro} {w : Stock m} {Leg α J C : Type}
        [Fintype Leg] [Fintype J] [Fintype C] [DecidableEq C]
        {c : ClockData Leg} {h : Chassis c} {tag : w.Leaf → α} {o : Orders c α J C}
        (a : Roster g tag o) {u : ℝ} (_hu : 0 < u)
        (v : o.Command h g.b), v.Proper g.p g.K g.B g.s u →
        ∃ P F, a.r.Delivers g.p g.D g.K g.R g.B g.s u tag v P F) : API := by
  apply api_of
  intro Leg _ c h g
  have : ∀ᶠ m in comap Micro.M atTop, Budget m g.s := by
    apply Growth.eventually
    intro U hu
    have b : BigMicro U id := tendsto_comap.mono_left hu
    exact (b.trunc.eventually (eventually_ge_atTop ⌈g.s^2⌉₊)).mono fun _ hn =>
      ⟨g.one, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)⟩
  filter_upwards [this, Launch.eventual g] with m bd L
  intro α J C _ _ _ w tag o ho
  let a : Roster g tag o := {
    batch := fun _ => (Batch.nonempty ho (L _ _).some).some
    valid := ho
    budget := bd
  }
  exact ⟨a.r, a.layout, fun _ hu v => H a hu v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Engine

