module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Jewel

/-!
# The pairing tray

There are two jobs (insert and pad) on the same tray. Their combined
stock use per dose is exactly the desired total weight of normal fees
before band mass.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

open Engine Rates Marks Pie Real
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ι : Type} {T : Tiara a ι} {b : ℕ}
    {p : Nat.Primes} {l : S.Scope p}


def tart (T : Tiara a ι) (p : Nat.Primes) (j : a.Buckle) :
    Tray T.base T.marks where
  pan := {
    k := j.1
    side := false
    pair := true
    dial := fun i => striker T.hub (a.buckles j) i.1
    Cut := Triptych.Ix (a.Horizon false j.1)
    slab := T.slab p j
    rank := (T.split j).lift 0 1
    stamp := fun w i => T.stamp j i.1 w }
  tag i := T.dock i.1
  variant i := (T.socket j i.1).2.2
  side := rfl

namespace Tart

variable (T p) (j : a.Buckle)

local notation "R" => T.tart p j

private lemma rows {A : Type} [AddCommMonoid A] (f : Bool → A) :
    (∑ i : (R).pan.Rows, f i.1) = ∑ i, f i := by
  rw [sum_binary (pair := (R).pan.pair) rfl, Fintype.sum_bool, add_comm]; rfl


abbrev kit (lever : Lever) (gear : Bool → Gear b) : (R).pan.Kit b :=
  ⟨lever, fun i => gear i.1⟩

lemma score (lever : Lever) (gear : Bool → Gear b) (q s) :
    (kit T p j lever gear).score q s =
    ∑ i, ∑ w, (T.slab p j w).length * (gear i).score lever q
      (MeterTree.Tape.read (s (T.atom j i w))) :=
  by rw [← rows T p j]; rfl

lemma resources : (R).resources = ∑ i, point (T.socket j i) :=
  by rw [← rows T p j]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma charge (f) : (R).pan.charge f = tally f (∑ i, T.spurt p j i) := by
  simp only [spurt, map_sum, map_smul, tally_point, smul_eq_mul]
  rw [← rows T p j]; rfl

abbrev losses (x : ℝ) := (T.split j).lift 0 x

lemma normal (x) : (R).pan.normal (losses T j x) = T.mass j * x := by
  change (∑ w, (T.slab p j w).mass * losses T j x w) = _
  rw [Finset.sum_eq_single_of_mem (Sum.inr true) (Finset.mem_univ _)]
  · rfl
  intro w _ ne
  rcases w with _|(_|_)
  · exact mul_zero _
  · exact mul_zero _
  · exact (ne rfl).elim

def slice (D : ℕ) (o : T.Order b) (run : Bool) : (R).pan.Slice b where
  toCommand := o.toCommand
  wage := T.pair o.g j
  limit := o.limit j
  run := run
  pad := T.pair o.h j - surcharge p b D * T.pair o.g j

variable {T p j} {D : ℕ}

lemma good (hg : T.Good p) (hk : l.Kinematics) : (R).pan.Good p :=
  ⟨hg.cover j, fun i => hk.sorted (subset_closure (hg.ordered (T.dock false)))
     ((T.socket j i.1).2.2),
   fun e => by cases e⟩


lemma aligned {X : T.Plates l} {g} (h : Ratio X g) : (R).Aligned X g :=
  fun _ => ⟨h.offset,h.degree⟩

local notation "q" => zoom p D

lemma valid (hg : T.Good p) {L B} (hL : 1 ≤ L) (hq : Pie.Big b q)
    {o : T.Order b} (h : o.Regular p D L B) (run) :
    (slice T p j D o run).Valid L B := by
  refine ⟨h.toRegular,h.range.pair _,⟨zero_le_one,le_rfl⟩, h.limit _, ⟨?_,?_⟩, fun a => by cases a⟩
  · change 0 ≤ T.pair o.h j - _
    rw [sub_nonneg, pair, pair, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.pad _) (hg.mass_pos _).le
  · refine (sub_le_self _ ?_).trans (h.range.extra _)
    exact mul_nonneg (div_nonneg (by positivity) hq.large.le)
      ((inv_pos.mpr (zero_lt_one.trans_le hL)).le.trans (h.range.pair _).1)

variable (j)

lemma use (hq : Pie.Big b q) (o : T.Order b) :
    ∑ r, (slice T p j D o r).use q = T.pair o.g j + T.pair o.h j := by
  rw [Fintype.sum_bool, (slice ..).use_pair hq rfl rfl, (slice ..).use_pad rfl]
  change 1 * T.pair o.g j * (1 + surcharge p b D) +
    (T.pair o.h j - surcharge p b D * T.pair o.g j) = _
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma fare (hg : T.Good p) (hq : Pie.Big b q) (o : T.Order b)
    (kit : (R).pan.Kit b) (i x) :
    ∑ r, (slice T p j D o r).fare kit q 1 i (losses T j x) =
    o.dose * ((o.g j + o.h j)*x + (
      T.pair o.g j * tally i.price (∑ lane, T.spurt p j lane)
        + (1*o.tax) * (kit.score q o.aim - kit.score q i.song))) := by
  have e := use j hq o
  rw [Fintype.sum_bool] at e
  rw [Fintype.sum_bool, Pan.Slice.fare, Pan.Slice.fare, charge, normal,
    ite_eq_left (by rfl), ite_eq_right (by intro h; cases h), add_zero]
  change o.dose * (_ + 1 * _) + o.dose * _ = _
  rw [one_mul, ← mul_add, add_right_comm, ← add_mul, e,
    ← mul_assoc _ (T.mass j), add_mul _ _ (T.mass j), hg.pair_mass, hg.pair_mass]
  rfl

lemma inputs (hg : T.Good p) (X : T.Plates l) (i) :
    (R).inputs X i =
      (X (T.dock i.1)).traj (striker T.hub (a.panel false j.1 j.2) i.1) j.1 := by
  change (X (T.dock i.1)).traj
    (striker (T.color (T.dock i.1)) (a.panel false j.1 j.2) i.1) j.1 = _
  rw [hg.same]


set_option backward.isDefEq.respectTransparency.types false in
lemma bite (hg : T.Good p) {o : T.Order b} {K u} (hu : 0 < u)
    {X : T.Plates l} {i cost} (h : o.Sees D K u X i cost) (run) :
    (slice T p j D o run).Bite D ((R).inputs X) ((R).output X)
      K u 1 i (losses T j (cost j)) := by
  obtain ⟨v,w,c,vv,ww⟩ := h.duet j
  rw [Pan.Slice.Bite, one_mul, one_mul]
  have scales r : u * losses T j (cost j) r = losses T j (u * cost j) r := by
    rcases r with _|(_|_)
    · exact mul_zero _
    · exact mul_zero _
    · rfl
  simp only [scales]
  refine ⟨h.small, ?_, (fun e => by cases e), ?_⟩
  · intro r
    let X₀ : l.Plate a false := X (T.dock false)
    refine ⟨fun lane => (T.split j).lift X₀.frame (if lane.1 then w else v) r,
      fun lane => ?_, ?_⟩
    · rcases r with _|(_|_)
      · exact h.usual (T.dock false) _ _
      · exact h.usual (T.dock false) _ _
      · rcases lane with ⟨_|_,_⟩
        · exact vv
        · exact ww
    intro t m hit
    refine ⟨(fun e => by cases e), fun e => ?_⟩
    have ex := c r t m hit
    rw [mul_add] at ex
    rw [inputs j hg, inputs j hg]
    exact ex
  · have lo := h.nonneg j
    have high := h.cap j
    have nz := mul_nonneg hu.le ((mul_nonneg (exp_pos _).le lo).trans high)
    rintro (_|(_|_))
    · exact ⟨le_rfl,(mul_zero _).trans_le nz⟩
    · exact ⟨le_rfl,(mul_zero _).trans_le nz⟩
    · refine ⟨mul_nonneg hu.le lo, ?_⟩
      exact (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left high hu.le)

end Tart
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
