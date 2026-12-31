module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Board
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Resolve
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.RayShrink
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.SquareBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Thin low side: dyadic descent and replication
-/

@[expose] public section

noncomputable section

/-!
## Bisection

Starting from the interval [0,log 2), repeatedly bisect in two
by cost. A greedy lemma for selecting intervals of a given level.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom

open Finset Real

def unitI : Seg := ⟨0, log 2⟩

def mid (I : Seg) : ℝ := log ((exp I.lo + exp I.hi) / 2)
def first (I : Seg) : Seg := ⟨I.lo, mid I⟩
def second (I : Seg) : Seg := ⟨mid I, I.hi⟩

open Classical

def level : ℕ → Finset Seg
  | 0 => {unitI}
  | n+1 => (level n).image first ∪ (level n).image second

def Node (n : ℕ) (I : Seg) : Prop := I ∈ level n

def ends (k : ℕ) : Finset ℝ := (level k).biUnion Seg.endpoints

lemma level_count (n : ℕ) : Count (level n) n := by
  induction n with
  | zero => rw [level, Nat.cast_zero]; exact Count.singleton _
  | succ n ih =>
    rw [level, Nat.cast_succ]
    exact (ih.image _).union (ih.image _) le_rfl le_rfl

lemma ends_count (k) : Count (ends k) (k + 1 : ℝ) :=
  (level_count k).biUnion fun _ _ => Count.endpoints _

lemma cost_unitI : unitI.cost = 1 := by
  unfold unitI Seg.cost
  rw [exp_zero, exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

lemma exp_mid (I) : exp (mid I) = (exp I.lo + exp I.hi) / 2 := exp_log (by positivity)

lemma cost_first (I) : (first I).cost = I.cost / 2 := by
  dsimp only [Seg.cost, first]
  rw [exp_mid]
  ring

lemma cost_second (I) : (second I).cost = I.cost / 2 := by
  dsimp only [Seg.cost, second]
  rw [exp_mid]
  ring

variable {n k : ℕ} {I J : Seg}

lemma topNode : Node 0 unitI := by rw [Node, level]; exact mem_singleton_self _

lemma node_zero : Node 0 I ↔ I = unitI := by rw [Node, level, mem_singleton]

lemma node_succ :
    Node (n + 1) J ↔ (∃ I, Node n I ∧ first I = J) ∨ (∃ I, Node n I ∧ second I = J) := by
  rw [Node, level, mem_union, mem_image, mem_image]; rfl

namespace Node

variable (h : Node n I)
include h

lemma left : Node (n+1) (first I) := node_succ.mpr (Or.inl ⟨_, h, rfl⟩)

lemma right : Node (n+1) (second I) := node_succ.mpr (Or.inr ⟨_, h, rfl⟩)

lemma cost : I.cost = (2 ^ n)⁻¹ := by
  induction n generalizing I with
  | zero => rw [node_zero.mp h, cost_unitI, pow_zero, inv_one]
  | succ n ih =>
    rw [pow_succ, mul_inv, ← div_eq_mul_inv]
    rcases node_succ.mp h with ⟨J, hj, rfl⟩ | ⟨J, hj, rfl⟩
    · rw [cost_first, ih hj]
    · rw [cost_second, ih hj]

lemma pos : I.Pos := by rw [← Seg.cost_pos, h.cost]; positivity

lemma inside : I ≤ unitI := by
  induction n generalizing I with
  | zero => rw [node_zero.mp h]
  | succ n ih =>
    rcases node_succ.mp h with ⟨J, hj, rfl⟩ | ⟨J, hj, rfl⟩
    · refine le_trans ?_ (ih hj)
      exact ⟨le_rfl, hj.right.pos.lt.le⟩
    · refine le_trans ?_ (ih hj)
      exact ⟨hj.left.pos.lt.le, le_rfl⟩

lemma lo : 0 ≤ I.lo := h.inside.1

lemma hi : I.hi ≤ log 2 := h.inside.2

lemma hi_le_one : I.hi ≤ 1 := by
  apply h.hi.trans
  rw [log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
  linarith only [add_one_le_exp 1]

lemma span : I.span ≤ I.cost :=
  (le_mul_of_one_le_left h.pos.span_pos.le (one_le_exp h.lo)).trans h.pos.cost_lower.le

lemma ends_level : I.endpoints ⊆ ends n :=
  fun _ hx => mem_biUnion.mpr ⟨I, h, hx⟩

end Node

lemma ends_mono : Monotone ends := by
  refine monotone_nat_of_le_succ fun n x hx => ?_
  obtain ⟨I, (h : Node n I), hx⟩ := mem_biUnion.mp hx
  rcases Seg.mem_endpoints.mp hx with rfl|rfl
  · exact h.left.ends_level (Seg.lo_endpoint _)
  · exact h.right.ends_level (Seg.hi_endpoint _)

lemma Node.ends_le (h : Node n I) (hn : n ≤ k) :
    I.endpoints ⊆ ends k :=
  h.ends_level.trans (ends_mono hn)

/-- Stable error down the bisection tree.
`c` has units of error per vertical length. -/
structure Stable (k : ℕ) (c : ℝ) (f : Seg → ℝ) : Prop where
  start : f unitI ≤ c
  step {n : ℕ} {I : Seg} : n < k → Node n I →
    f (first I) + f (second I) ≤ f I + c * I.cost

namespace Stable

variable {c : ℝ} {f : Seg → ℝ}

lemma sum {ι : Type*} [Fintype ι] {c : ι → ℝ} {f : ι → Seg → ℝ}
    (h : ∀ i, Stable k (c i) (f i)) :
    Stable k (∑ i, c i) (fun I => ∑ i, f i I) where
  start := sum_le_sum fun i _ => (h i).start
  step hn hi := by
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (h i).step hn hi

lemma select_level (h : Stable k c f) (hn : n ≤ k) :
    ∃ I, Node n I ∧ f I ≤ (n + 1) * c * I.cost := by
  induction n with
  | zero =>
    refine ⟨unitI, topNode, ?_⟩
    rw [Nat.cast_zero, zero_add, one_mul, cost_unitI, mul_one]
    exact h.start
  | succ n ih =>
    obtain ⟨I, hi, hi'⟩ := ih (le_of_lt hn)
    rw [Nat.cast_succ]
    rcases le_total (f (first I)) (f (second I)) with g | g
    · refine ⟨_, hi.left, ?_⟩
      rw [cost_first]
      linarith only [h.step hn hi, hi', g]
    · refine ⟨_, hi.right, ?_⟩
      rw [cost_second]
      linarith only [h.step hn hi, hi', g]

lemma select_many {ι : Type*} [Fintype ι] {f : ι → Seg → ℝ}
    (h : ∀ i, Stable k c (f i))
    (hn : ∀ i I, Node k I → 0 ≤ f i I) :
    ∃ I, Node k I ∧ ∀ i, f i I ≤ (k + 1) * Fintype.card ι * c * I.cost := by
  obtain ⟨I, hi, hi'⟩ := (sum h).select_level le_rfl
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hi'
  exact ⟨I, hi, fun i =>
    (single_le_sum (f := fun j => f j I) (fun j _ => hn j _ hi) (mem_univ i)).trans hi'⟩

end Stable
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom

/-!
## Zooming in a thin low side

We bisect by cost and shrink the degree at the same pace. Detection
by edge observations persists (in an average sense), since bisecting
cells of **the tree** amounts just to splitting the list of observations,
and because halving degree costs little joint rank.

For the latter fact we assume:

* detection by **some** full-depth schedule at child degree;
* an upper bound at doubled degree on the rank of the lifted full
  schedule.

These follow later from auxiliary probes and tiny RR. The full schedule
may vary with the level and may use extra primes; the final squares
retain the same taps.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom

open Restr Finset Function

variable {V A G L ι κ : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (x : A → ℝ) (a : V → ℝ)
variable [Fintype ι] [Fintype κ] (Q : Meshed L ι) (U : Meshed L κ)

/-- Joint edge observations and their cost of detection. -/
def joint : Sb (D.box x a) :=
  univ.sup (uncurry (edge D W x a lab P Q U))

def cost : ℝ :=
  P.vol - rk (joint D W lab P x a Q U) + P.ε * P.vol

abbrev LocalSquare (e : ℝ) : Prop :=
  Square (len C).sb (vertex D W x a lab (Q.lowOrd P.d) Q P.taps) (Q.lowMass P.vol)
    (vertex D W x a lab (U.highOrd P.H) U P.taps) (U.highMass P.vol)
    (edge D W x a lab P Q U) (P.weight Q U) e

def allLow (t : V → ℝ) : Sb (D.box x a) :=
  univ.sup (vertex D W x a lab (Q.lowOrd P.d) Q t)

/-- Local estimates in one node. -/
structure Scope : Prop where
  contact : Contact D W x lab P Q U
  volume : (len C).sb (⊤ : Sb (D.box x a)) = P.vol
  nonpos : a ≤ 0
  taps : 0 ≤ P.taps
  covers : P.Covers Q.toSide U.toSide P.taps
  margins : Margins D W lab P x a P.taps P.taps Q U (P.ε * P.vol)
  weight : ∑ z, uncurry (P.weight Q U) z ≤ P.vol + P.ε * P.vol
  double : ∃ t ≥ P.taps,
    P.vol - P.ε * P.vol ≤ rk (allLow D W lab P x a Q t) ∧
    rk (allLow D W lab P x (a + a) Q (t - a)) ≤ P.vol + P.ε * P.vol

namespace Scope

variable {D W lab P x a Q U} (h : Scope D W lab P x a Q U)
include h

lemma fee : 0 ≤ P.ε * P.vol :=
  mul_nonneg h.contact.ε_pos.le h.contact.vol_pos.le

lemma cost_nonneg : 0 ≤ cost D W lab P x a Q U :=
  add_nonneg (sub_nonneg.mpr ((rk_mono le_top).trans_eq h.volume)) h.fee

lemma cost_bound (hs : LocalSquare D W lab P x a Q U (P.ε * P.vol)) :
    cost D W lab P x a Q U ≤ 3 * P.ε * P.vol := by
  have g : P.vol - 2 * (P.ε * P.vol) ≤ rk (joint D W lab P x a Q U) := by
    have g := hs.edges.detect
    rw [h.volume] at g
    exact g
  unfold cost
  linarith only [g]

lemma square [Finite G] [Finite L] :
    LocalSquare D W lab P x a Q U (cost D W lab P x a Q U) :=
  h.contact.square h.volume h.taps h.covers h.covers h.margins
    ⟨h.weight, by rw [sub_sub_cancel]; exact le_rfl⟩ le_rfl

lemma doubling [Finite L] :
    rk (joint D W lab P x (a + a) Q U) ≤
      rk (joint D W lab P x a Q U) + 2 * (P.ε * P.vol) := by
  obtain ⟨t, ht, hl, hu⟩ := h.double
  let J b := joint D W lab P x b Q U
  let Y := allLow D W lab P x (a + a) Q (t - a)
  let f := D.shrink x (a + a) x a
  have hd := h.contact.diagram
  have hx := h.contact.horiz
  have hw := h.contact.ord_pos.le
  have ha : a + a ≤ a := add_le_of_nonpos_right h.nonpos
  have hj : J (a+a) ≤ Y := by
    refine Finset.sup_le fun p _ => le_sup_of_le (mem_univ p.1)
      ((h.contact.edge_left h.covers h.taps p.1 p.2).trans ?_)
    exact hd.row_depth hx (ht.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h.nonpos)))
  have hj' : f.push (J (a+a)) ≤ J a := by
    unfold J joint
    rw [push_sup_finset]
    exact sup_mono_fun fun p _ =>
      hd.push_row_le le_rfl hx ha hw (h.contact.low_short _) (add_le_add ha le_rfl)
  have he : f.push Y = allLow D W lab P x a Q t := by
    dsimp only [Y, allLow]
    rw [push_sup_finset]
    exact sup_congr rfl fun i _ =>
      hd.push_row le_rfl hx ha hw (h.contact.low_short _) (fun _ => rfl)
        (by rw [add_assoc, add_sub_cancel])
  have g := f.gap_push Y (J (a+a))
  rw [gap_of_ge (f.push_mono hj), gap_of_ge hj, he] at g
  change rk (J (a+a)) ≤ rk (J a) + _
  change rk Y ≤ _ at hu
  linarith only [g, hl, hu, rk_mono hj']

end Scope

/-! ## At an interval -/

def zoom (I : Seg) : Route V L := { P with d := P.d * I.cost }

omit [Fintype V] in
lemma zoom_unitI : zoom P unitI = P := by rw [zoom, cost_unitI, mul_one]

omit [Fintype V] in
lemma zoom_vol (I) : (zoom P I).vol = P.vol * I.cost :=
  (mul_assoc ..).symm

def levelFloor (I : Seg) : V → ℝ := I.cost • a

variable (B : Board) (S : Finset L)

abbrev strip (I : Seg) : Meshed L (B.LowIx I) := B.low ⟨I, S⟩

omit [Fintype V] in
lemma strip_order {I} (hi : I.Pos) :
    (strip B S I).lowOrd (zoom P I).d = (strip B S unitI).lowOrd P.d := by
  let d := (strip B S unitI).density
  change P.d * I.cost / (I.cost * d) = P.d / (unitI.cost * d)
  rw [cost_unitI, one_mul, mul_comm P.d, mul_div_mul_left _ _ hi.cost_pos.ne']

variable {B S}

omit [Fintype A] [Measured C] [Fintype κ] in
lemma edge_eq {I J : Seg} (hi : I.Pos) (hj : J.Pos)
    {z : (strip B S I).Vert} {w : (strip B S J).Vert}
    (hs : (strip B S I).seg z = (strip B S J).seg w)
    (hl : (strip B S I).label z = (strip B S J).label w)
    (y : U.Vert) :
    edge D W x a lab (zoom P I) (strip B S I) U z y =
      edge D W x a lab (zoom P J) (strip B S J) U w y := by
  have lk (v) : (zoom P I).Link (strip B S I) U z y v ↔
      (zoom P J).Link (strip B S J) U w y v := by
    constructor
    · exact fun h => ⟨h.active, by rw [← hl]; exact h.label, by rw [← hs]; exact h.inside⟩
    · exact fun h => ⟨h.active, by rw [hl]; exact h.label, by rw [hs]; exact h.inside⟩
  simp only [edge, mask, Meshed.part, Route.depth, Route.factor, hs, hl,
    strip_order P B S hi, strip_order P B S hj]
  congr 1
  funext v
  split
  · rw [ite_eq_left ((lk v).mp ‹_›)]
    rfl
  · rw [ite_eq_right (mt (lk v).mpr ‹_›)]

private lemma exists_same {I J : Seg}
    (hi : B.Marks I) {z : (strip B S I).Vert} (hz : (strip B S I).seg z ≤ J) :
    ∃ w : (strip B S J).Vert, (strip B S I).seg z = (strip B S J).seg w ∧
      (strip B S I).label z = (strip B S J).label w := by
  have hmem : z.1.seg ∈ J.cells B.lowCuts := by
    have e : I.endpoints ∪ B.lowCuts ⊆ J.endpoints ∪ B.lowCuts :=
      (union_subset (hi.trans B.coarse_low) (Subset.refl _)).trans subset_union_right
    obtain ⟨hl, hr, hp, -, hc⟩ := Seg.mem_cells.mp z.1.mem
    exact Seg.mem_cells.mpr ⟨e hl, e hr, hp, hz, hc⟩
  exact ⟨(⟨_, hmem⟩, z.2), rfl, rfl⟩

omit [Fintype A] [Measured C] in
lemma edge_le_joint (z y) : edge D W x a lab P Q U z y ≤ joint D W lab P x a Q U := by
  have := le_sup (f := uncurry (edge D W x a lab P Q U)) (mem_univ (z,y))
  exact this

variable (B S) {n k : ℕ} {I : Seg}

omit [Fintype A] [Measured C] in
private lemma split_joint (hi : Node n I) (hm : B.Marks I) (hb : B.Marks (first I)) :
    let f J := joint D W lab (zoom P J) x a (strip B S J) U
    f I ≤ f (first I) ⊔ f (second I) := by
  intro f
  apply Finset.sup_le
  rintro ⟨z,y⟩ -
  have aux {J : Seg} (hj : J.Pos) (hz : z.1.seg ≤ J) :
      edge D W x a lab (zoom P I) (strip B S I) U z y ≤ f J := by
    obtain ⟨w, hw, hw'⟩ := exists_same hm (z := z) hz
    exact (edge_eq D W lab P x a U hi.pos hj hw hw' y).le.trans
      (edge_le_joint D W lab (zoom P J) x a (strip B S J) U w y)
  have hz := (Seg.mem_cells.mp z.1.mem).2.2.2.1
  rcases z.1.clear (B.coarse_low (hb (Seg.hi_endpoint _))) with hc|hc
  · exact le_sup_of_le_right (aux hi.right.pos ⟨hc, hz.2⟩)
  · exact le_sup_of_le_left (aux hi.left.pos ⟨hz.1, hc⟩)

def loss (I : Seg) : ℝ :=
  cost D W lab (zoom P I) x (levelFloor a I) (strip B S I) U

/-- Data for the descent. -/
structure Study (k : ℕ) : Prop where
  marks {n : ℕ} {I : Seg} (hn : n ≤ k) (hi : Node n I) : B.Marks I
  top : LocalSquare D W lab P x a (strip B S unitI) U (P.ε * P.vol)
  scope {n : ℕ} {I : Seg} (hn : n ≤ k) (hi : Node n I) :
    Scope D W lab (zoom P I) x (levelFloor a I) (strip B S I) U

variable {D W lab P x a U B S}

lemma Study.stable [Finite L] (h : Study D W lab P x a U B S k) :
    Stable k (3 * P.ε * P.vol) (loss D W lab P x a U B S) := by
  constructor
  · unfold loss
    have ht := h.scope (Nat.zero_le _) topNode
    rw [zoom_unitI, levelFloor, cost_unitI, one_smul] at ht ⊢
    exact ht.cost_bound h.top
  intro n I hn hi
  unfold loss cost
  have s := h.scope hn.le hi
  have t := (h.scope hn hi.left).doubling
  have u := (h.scope hn hi.right).doubling
  have hf {J} (hc : Seg.cost J = I.cost / 2) :
      levelFloor a J + levelFloor a J = levelFloor a I := by
    rw [levelFloor, ← add_smul, hc, add_halves]; rfl
  rw [hf (cost_first I)] at t
  rw [hf (cost_second I)] at u
  have v := (rk_mono (split_joint D W lab P x (levelFloor a I) U B S hi
    (h.marks hn.le hi) (h.marks hn hi.left))).trans
      ((isRank_rk (Sb.rk_bot _)).sup_le ..)
  have hp := s.fee
  have he (J) : (zoom P J).ε = P.ε := rfl
  simp only [he, zoom_vol, cost_first, cost_second] at hp t u ⊢
  linarith only [v, t, u, hp]

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom

/-!
## Replication

Collect squares on many objects into one square on their biproduct.

For the thin-side application combine dyadic zooming on a
system of narrow boxes, splitting a large box by Chinese
remaindering. This gives a system of squares on the large
box dominating the low observations of the large box.
Error accumulates proportionally to width.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

section

variable {C : Ac} [Abel C] {X : C} {I ι κ : Type*} [Fintype I] {Y : I → C}
variable (f : ∀ i, Mor X (Y i))

def combine (V : ∀ i, Sb (Y i)) : Sb X :=
  (bipro.lift f).pull (Sb.prodPi V)

lemma le_combine_iff (W : Sb X) (V : ∀ i, Sb (Y i)) :
    W ≤ combine f V ↔ ∀ i, (f i).push W ≤ V i := by
  rw [combine, ← Mor.push_le_iff, Sb.le_prodPi_iff]
  simp_rw [← Mor.seq_push, bipro.lift_proj]

lemma combine_mono : Monotone (combine f) :=
  fun _ _ h => (bipro.lift f).pull_mono (Sb.prodPi_le_prodPi.mpr h)

lemma combine_top : combine f (fun _ => ⊤) = ⊤ := by
  simp [combine]

variable {f} (hf : (bipro.lift f).IsIso)
include hf

lemma combine_bot : combine f (fun _ => ⊥) = ⊥ := by
  simp [combine, hf.monic.ker]

lemma combine_sup (V W : ∀ i, Sb (Y i)) :
    combine f (fun i => V i ⊔ W i) = combine f V ⊔ combine f W := by
  rw [combine, Sb.prodPi_sup, hf.epic.pull_sup]; rfl

lemma sup_combine (s : Finset ι) (V : ∀ i, ι → Sb (Y i)) :
    (s.sup fun z => combine f fun i => V i z) = combine f fun i => s.sup (V i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [combine_bot hf]
  | @insert z s _ ih =>
    simp_rw [sup_insert, ih, combine_sup hf]

lemma len_combine (ℓ : Length C ℝ) (V : ∀ i, Sb (Y i)) :
    ℓ.sb (combine f V) = ∑ i, ℓ.sb (V i) := by
  rw [combine, ℓ.sb_pull, hf.epic.range, inf_top_eq, hf.monic.ker, ℓ.sb_bot, add_zero,
    ℓ.sb_prodPi]

variable [Fintype ι] {ℓ : Length C ℝ}
variable {V : ∀ i, ι → Sb (Y i)} {m : I → ι → ℝ} {ε : I → ℝ}

theorem balanced_combine (h : ∀ i, Balanced ℓ.sb (V i) (m i) (ε i)) :
    Balanced ℓ.sb (fun z => combine f fun i => V i z) (fun z => ∑ i, m i z) (∑ i, ε i) where
  nonneg z := sum_nonneg fun i _ => (h i).nonneg z
  total := by
    rw [sum_comm, ← combine_top f, len_combine hf, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (h i).total)
  error s := by
    rw [sum_comm, sup_combine hf, len_combine hf, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (h i).error s)

theorem square_combine [Fintype κ] {U : ∀ i, κ → Sb (Y i)} {n : I → κ → ℝ}
    {E : ∀ i, ι → κ → Sb (Y i)} {w : I → ι → κ → ℝ}
    (h : ∀ i, Square ℓ.sb (V i) (m i) (U i) (n i) (E i) (w i) (ε i)) :
    Square ℓ.sb
      (fun z => combine f fun i => V i z) (fun z => ∑ i, m i z)
      (fun y => combine f fun i => U i y) (fun y => ∑ i, n i y)
      (fun z y => combine f fun i => E i z y) (fun z y => ∑ i, w i z y) (∑ i, ε i) where
  left := balanced_combine hf fun i => (h i).left
  right := balanced_combine hf fun i => (h i).right
  edges := balanced_combine hf fun i => (h i).edges
  capped z y := by
    rw [len_combine hf]
    exact sum_le_sum fun i _ => (h i).capped z y
  le_left z y := combine_mono f (fun i => (h i).le_left z y)
  le_right z y := combine_mono f (fun i => (h i).le_right z y)

end

namespace Zoom

open Restr

variable {V A G L ι κ R : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable [Fintype R]
variable (P : Route V L) (x : A → ℝ) (a : V → ℝ)
variable (y : R → A → ℝ)

def slots (r : R) := D.shrink x a (y r) a

/-- Width replication available. -/
structure Slats : Prop where
  le (r) : y r ≤ x
  crt : (bipro.lift (slots D x a y)).IsIso

variable [Fintype ι] [Fintype κ] (Q : Meshed L ι) (U : Meshed L κ)

/-- There is a square on the large box, on top of the low vertices,
with edges supported on the matrix. -/
def Twin (Y : U.Vert → Sb (D.box x a)) (e : ℝ) : Prop :=
  ∃ X m n E w, Square (len C).sb X m Y n E w e ∧
    vertex D W x a lab (Q.lowOrd P.d) Q P.taps ≤ X ∧
    ∀ z h, 0 < w z h → 0 < P.weight Q U z h

def combinedHigh (h : U.Vert) : Sb (D.box x a) :=
  combine (slots D x a y) fun r =>
    vertex D W (y r) a lab (U.highOrd P.H) U P.taps h

variable {D W lab P x a y Q U}

lemma Slats.twin [Finite G] [Finite L] (h : Slats D x a y)
    (s : ∀ r, Scope D W lab P (y r) a Q U)
    {e : ℝ} (he : ∑ r, cost D W lab P (y r) a Q U ≤ e) :
    Twin D W lab P x a Q U (combinedHigh D W lab P x a y U) e := by
  refine ⟨_, _, _, _, _, (square_combine h.crt (fun r => (s r).square)).mono he, ?_, ?_⟩
  · intro z
    rw [le_combine_iff]
    intro r
    have c := (s r).contact
    exact c.diagram.push_row_le (h.le r) c.horiz le_rfl c.ord_pos.le (c.low_short z) le_rfl
  · intro z h hw
    exact lt_of_not_ge fun hn => hw.not_ge (sum_nonpos (fun _ _ => hn))

theorem select_twins
    {α β : Type} [Fintype α] [Fintype β] [Finite G] [Finite L]
    {B : Board} {k : ℕ}
    {S : α → Finset L} {U : β → Meshed L κ}
    (h : ∀ I, Node k I → Slats D x (levelFloor a I) y)
    (s : ∀ i j r, Study D W lab P (y r) a (U j) B (S i) k)
    {e : ℝ} (he : ∀ I, Node k I →
      (k + 1) * Fintype.card α * Fintype.card β * (3 * P.ε) *
        (Fintype.card R * (zoom P I).vol) ≤ e) :
    ∃ I, Node k I ∧
      ∃ Y : ∀ j, (U j).Vert → _, ∀ i j, Twin D W lab (zoom P I) x (levelFloor a I)
        (strip B (S i) I) (U j) (Y j) e := by
  obtain ⟨I, hi, hv⟩ := Stable.select_many
    (fun p : α × β => Stable.sum fun r => (s p.1 p.2 r).stable)
    (fun p _ hi => sum_nonneg fun r _ => ((s p.1 p.2 r).scope le_rfl hi).cost_nonneg)
  refine ⟨I, hi, fun j => combinedHigh D W lab (zoom P I) x (levelFloor a I) y (U j), ?_⟩
  intro i j
  refine (h _ hi).twin (fun r => (s i j r).scope le_rfl hi) ?_
  refine (hv (i,j)).trans (le_trans ?_ (he I hi))
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, zoom_vol]
  exact le_of_eq (by ring)

end Zoom
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
