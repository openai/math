module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Launch

/-!
# Packet batches

Real masses for all packets belonging to one job. Capacities here are
ideal widths (the underlying physical rates round upwards).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Rates Real Finset

variable {g : Bounds} {m : Micro} {w : Stock m} {Leg α J C : Type}
  {c : ClockData Leg} {tag : w.Leaf → α} {o : Orders c α J C}

abbrev Job.t (e : Job c α) (g : Bounds) := g.tree e.pair e.run

abbrev Job.due (e : Job c α) (g : Bounds) :=
  e.width * load g.b g.q e.pair e.run

structure Piece (g : Bounds) (tag : w.Leaf → α) (o : Orders c α J C) (j : J) where
  z : Branch g (o.job j).pair (o.job j).run
  leaf : Lane (o.job j).pair → w.Leaf
  color : Option C
  wt : ℝ
  pos : 0 < wt
  lit : z.lit = color.isSome
  focus (i : C) : color = some i → j = o.focus i
  at_leaf (l) : tag (leaf l) = (o.job j).tag l
  shifts (x) : z.recut x ∈ m.recuts

positivity_by Piece.wt _ using Piece.pos

variable [Fintype Leg]

def share (c : ClockData Leg) (tag : w.Leaf → α) (k : w.Leaf) :=
  c.variantWidth (w.chip k) m (w.worker k) / capacity c tag (tag k)

lemma capacity_pos (c : ClockData Leg) (tag : w.Leaf → α) (k : w.Leaf) :
    0 < capacity c tag (tag k) := by
  unfold capacity
  apply lt_of_lt_of_le _ (single_le_sum (by intros; positivity) (mem_univ k))
  rw [ite_eq_left rfl]; positivity

lemma share_pos (c : ClockData Leg) (tag : w.Leaf → α) (k : w.Leaf) :
    0 < share c tag k := div_pos (by positivity) (capacity_pos ..)

positivity_by share _ _ _ using share_pos

lemma share_mul (c : ClockData Leg) (tag : w.Leaf → α) (k : w.Leaf) :
    share c tag k * capacity c tag (tag k) = c.variantWidth (w.chip k) m (w.worker k) :=
  div_mul_cancel₀ _ (capacity_pos ..).ne'

structure Batch [Fintype C] [DecidableEq C]
    (g : Bounds) (tag : w.Leaf → α) (o : Orders c α J C) (j : J) where
  Item : Type
  [fin : Fintype Item]
  e : Item → Piece g tag o j
  total : ∑ a, (e a).wt * exp (-(e a).z.root) = (o.job j).width
  tip (i : C) (h : j = o.focus i) : (o.job j).width / (100 * Fintype.card C) ≤
    ∑ a, if (e a).color = some i then (e a).wt else 0
  supply (l k v) :
    ∑ a, ∑ x, (if (e a).leaf l = k ∧ (e a).z.recut x = v then (e a).wt else 0) ≤
      share c tag k * (1+g.B⁻¹) * Yields m v * (o.job j).due g

attribute [instance] Batch.fin

namespace Batch

private structure Coupling (tag : w.Leaf → α) (e : Job c α) where
  Y : Type
  [fin : Fintype Y]
  leaf : Y → Lane e.pair → w.Leaf
  wt : Y → ℝ
  at_leaf (y l) : tag (leaf y l) = e.tag l
  pos (y) : 0 < wt y
  total : ∑ y, wt y = 1
  marginal (l k) : (∑ y, if leaf y l = k then wt y else 0) ≤ share c tag k

attribute [instance] Coupling.fin

private lemma couple (e : Job c α) (hc : ∀ l, 0 < capacity c tag (e.tag l)) :
    Nonempty (Coupling tag e) := by
  classical
  let S (l) := {k // tag k = e.tag l}
  let f l (k : S l) := share c tag k.val
  have kept (l) (h : w.Leaf → ℝ) :
      ∑ y : S l, h y.val = ∑ k, if tag k = e.tag l then h k else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) h).symm
  have total l : ∑ k, f l k = 1 := by
    rw [← mul_left_inj' (hc l).ne', sum_mul, one_mul]
    simp only [f]
    rw [kept l (fun k => share c tag k * capacity c tag (e.tag l)), capacity]
    refine sum_congr rfl fun k _ => ?_
    split
    · rename_i hk
      rw [←hk]
      exact share_mul ..
    · rfl
  refine ⟨⟨∀ l, S l, fun y l => (y l).val, fun y => ∏ l, f l (y l), fun y l => (y l).prop,
    fun y => prod_pos (fun _ _ => share_pos ..), ?_, ?_⟩⟩
  · rw [← Fintype.prod_sum]
    simp [total]
  intro l k
  let test (x : w.Leaf) := if x=k then (1:ℝ) else 0
  let f' i (y : S i) := (if l=i then test y.val else 1) * f i y
  have h (y : ∀ i, S i) :
      (if (y l).val = k then ∏ i, f i (y i) else 0) = ∏ i, f' i (y i) := by
    simp only [f', prod_mul_distrib, Fintype.prod_ite_eq]
    simp [test, ite_mul]
  simp_rw [h, ← Fintype.prod_sum]
  rw [prod_eq_single l]
  · simp only [f', ite_true, f]
    rw [kept l (fun k => test k * share c tag k), sum_eq_single k]
    · split
      · simp [test]
      · positivity
    · intro x _ hx; simp [test, hx]
    · simp
  · intro i _ h
    simp [f', Ne.symm h, total]
  · simp

variable [Fintype J] [Fintype C] {j : J}

private lemma venues (ho : o.Valid g.b g.q g.B tag) (hw : 0 < (o.job j).width)
    (l : Lane (o.job j).pair) :
    0 < capacity c tag ((o.job j).tag l) := by
  have hl j : 0 < load g.b g.q (o.job j).pair (o.job j).run :=
    zero_lt_one.trans_le (g.load_interval _ _).1
  apply lt_of_lt_of_le _ (ho.capacity ((o.job j).dock l))
  apply mul_pos (by positivity)
  unfold Job.debit
  refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => sum_nonneg fun _ _ => by
      have := hl j; have := ho.nonneg j; positivity) (mem_univ j))
  have := hl j
  apply lt_of_lt_of_le _ (single_le_sum (by intros; positivity) (mem_univ l))
  rw [ite_eq_left rfl]
  positivity

variable [DecidableEq C]

private lemma make (ho : o.Valid g.b g.q g.B tag) (hw : 0 < (o.job j).width)
    (L : Launch g (o.job j).pair (o.job j).run m) :
    Nonempty (Batch g tag o j) := by
  classical
  obtain ⟨Z⟩ := couple (o.job j) (venues ho hw)
  let Item := Option C × Z.Y × L.S
  let rate := (o.job j).width / Fintype.card (Option C)
  have rp : 0 < rate := by unfold rate; positivity
  have rt : (∑ _i : Option C, rate) = (o.job j).width := by
    simp only [sum_const, card_univ, nsmul_eq_mul, rate]
    field_simp
  let co (a : Item) := a.1.filter fun i => decide (j = o.focus i ∧ a.2.2.val ≤ 1)
  have ci a i : co a = some i ↔ a.1 = some i ∧ j = o.focus i ∧ a.2.2.val ≤ 1 := by
    simp [co]
  have lit (a : Item) (hlit : (co a).isSome = true) :
      (o.job j).pair = false ∧ (o.job j).run = true ∧ a.2.2.val ≤ 1 := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hlit
    obtain ⟨-, hj, hn⟩ := (ci _ _).mp hi
    obtain ⟨hp, hr, -⟩ := ho.focus i
    rw [←hj] at hp hr
    exact ⟨hp, hr, hn⟩
  let e (a : Item) : Piece g tag o j := {
    z := ⟨a.2.2.val, (co a).isSome, L.range a.2.2, lit a⟩
    leaf := Z.leaf a.2.1
    color := co a
    wt := rate * (Z.wt a.2.1 * L.wt a.2.2)
    pos := mul_pos rp (mul_pos (Z.pos _) (L.pos _))
    lit := rfl
    focus := fun i h => ((ci _ i).mp h).2.1
    at_leaf := Z.at_leaf _
    shifts := L.shifts _
  }
  refine ⟨⟨Item, e, ?_, ?_, ?_⟩⟩
  · simp only [Item, Fintype.sum_prod_type, e, mul_assoc]
    refine Eq.trans (sum_congr rfl fun _ _ => ?_) rt
    simp_rw [← mul_sum, L.normal, mul_one, Z.total, mul_one]
  · intro i hj
    simp only [Item, Fintype.sum_prod_type]
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg (by intros; split; exact (e _).pos.le; exact le_rfl)) (mem_univ (some i)))
    simp only [e, ci, true_and, and_iff_right hj]
    simp_rw [← mul_ite_zero, ← mul_sum]
    rw [← sum_mul, Z.total, one_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left L.tip rp.le)
    have : (1:ℝ) ≤ Fintype.card C := by
      let : Nonempty C := ⟨i⟩
      exact_mod_cast Fintype.card_pos
    simp only [rate, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith
  · intro l k v
    let price (y : Z.Y) := if Z.leaf y l = k then Z.wt y else 0
    let fills (r : L.S) (x : ((o.job j).t g).Pool) :=
      if r.val + g.lag x = v then L.wt r else 0
    have cost i y r (x : ((o.job j).t g).Pool) :
        let u := e (i, y, r)
        (if u.leaf l = k ∧ u.z.recut x = v then u.wt else 0) =
          rate * (price y * fills r x) := by
      change (if Z.leaf y l = k ∧ r.val + g.lag x = v then _ else _) = _
      rw [ite_and]
      unfold price fills
      split_ifs <;> first | rfl | simp
    simp only [Item, Fintype.sum_prod_type]
    have sums i :
        (∑ y, ∑ r, ∑ x, let u := e (i, y, r)
          if u.leaf l = k ∧ u.z.recut x = v then u.wt else 0) =
            rate * ((∑ y, price y) * ∑ r, ∑ x, fills r x) := by
      simp_rw [cost, ← mul_sum, ← sum_mul]
    simp_rw [sums, ← sum_mul, rt]
    have hp : 0 ≤ ∑ r, ∑ x, fills r x :=
      sum_nonneg fun r _ => sum_nonneg fun _ _ => by
        unfold fills; have := L.pos r; positivity
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Z.marginal l k) (L.supply v) hp (by positivity)) hw.le) ?_
    exact le_of_eq (by unfold Job.due; ring)

lemma nonempty (ho : o.Valid g.b g.q g.B tag)
    (L : Launch g (o.job j).pair (o.job j).run m) :
    Nonempty (Batch g tag o j) := by
  rcases (ho.nonneg j).eq_or_lt with h|h
  · refine ⟨⟨Empty, Empty.elim, ?_, ?_, ?_⟩⟩ <;> simp [Job.due, ←h]
  · exact make ho h L

end Batch
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

