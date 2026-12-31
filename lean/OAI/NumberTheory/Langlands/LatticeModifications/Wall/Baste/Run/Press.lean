module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste.Patchwork
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon.Bind

/-!
# Press

Print the priced coupons at a sufficiently late stage of a unary
canvas run. Account losses only when the well gate doesn't open
all the way at a hit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste.Run

open AG Insertion Farm Filter

variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
  {R : Roster} {S : Shape R}
  {X Z : Type*} {b : Baste I}
  (r : b.Run X Z)
  (D : Till S Z)

def printAt (i : D.Stage) : (D.farm i).Print b.knot where
  top := D.fee i r.top
  tip k := (r.coupon k).binding D i

def miss (z : Z) : Prop :=
  b.Hit r.w r.u (r.π z) ∧ r.cap z ≠ r.ρ

/-- Allowed losses on charged rows. -/
def Loss (M : D.Horizon) (i : D.Stage) (c : (D.farm i).Crop) (ε : ℝ) : Prop :=
  ∀ s : Finset c.ι, (∀ n ∈ s, r.miss (D.look i (c.row n))) →
    ∑ n ∈ s, c.load (M i - D.fc i r.bill) n ≤ ε

structure Scale (M B : D.Horizon) (i : D.Stage) : Prop where
  good : r.Good D M B
  bound (k) : (r.coupon k).Bound D (fun _ => b.c.σ • M) B i
  counts (c : (D.farm i).Crop) (hc : c.Detailed) :
    r.forge.Counts D (fun _ => b.c.σ • M) i c
  top (y : D.Arc i) : y.eval (D.fee i r.top) = r.u * r.top (D.look i y)
  cap (y : D.Arc i) : y.eval (D.fee i r.cap) = r.u * r.cap (D.look i y)

variable {r D} {M B : D.Horizon}

lemma Good.scale (h : r.Good D M B) :
    ∀ᶠ i in D.filter, r.Scale D M B i := by
  filter_upwards [eventually_all.mpr fun k => (h.coupon k).bind h.forge h.till,
    h.forge.counts h.till,h.top.fee h.till,h.gold.paid.fee h.till] with i a c t e
  exact ⟨h,a,c,fun y => by rw [← h.money]; exact t.2 y,
    fun y => by rw [← h.money]; exact e.2 y⟩

namespace Scale

variable {i : D.Stage} (h : r.Scale D M B i)
include h

lemma unit_pos : 0 < r.u := h.good.money ▸ h.good.till.money_pos

lemma tip (k) :
    (D.farm i).VTip ((r.printAt D i).tip k) (r.u * b.κ) (B i) (D.fee i r.cap) := by
  rw [← h.good.money]
  refine (h.bound k).backs fun y => ?_
  obtain ⟨a,s,d⟩ := h.good.bounds k (D.look i y)
  rw [h.cap,h.good.money]
  exact ⟨mul_nonneg h.unit_pos.le s.1,mul_nonneg h.unit_pos.le d.1,
    mul_le_mul_of_nonneg_left a.2 h.unit_pos.le⟩

lemma active {k y} (hy : y ∈ (r.printAt D i).region k) :
    k.colors = (b.grid r.w r.u (r.π (D.look i y))).close b.c.τ ∧
    r.cap (D.look i y) = r.ρ := by
  refine h.good.active ?_
  intro e
  apply hy
  change (((r.coupon k).binding D i).map _).Flat
  rw [(h.bound k).site]
  exact e.also _

lemma opens {y} (hy : y ∈ (r.printAt D i).hall) :
    r.cap (D.look i y) = r.ρ := by
  obtain ⟨_,hk⟩ := Set.mem_iUnion.mp hy
  exact (h.active hk).2

lemma share (k) {y} (hy : y ∈ (r.printAt D i).hall) :
    y.eval (r.printAt D i).top - y.eval ((r.printAt D i).tip k).apex =
      r.u * ∑ j ∈ k.paid, (b.grid r.w r.u (r.π (D.look i y))).bid j := by
  have e := congrArg Tip.apex ((h.bound k).site y)
  change y.eval ((r.printAt D i).tip k).apex = D.money * (r.coupon k).apex _ at e
  rw [e,h.good.money,← h.good.share (h.opens hy) k,mul_sub,← h.top]
  rfl

lemma max (y : D.Arc i) : y.eval (r.printAt D i).top ≤ r.u := by
  change y.eval (D.fee i r.top) ≤ _
  rw [h.top]
  exact mul_le_of_le_one_right h.unit_pos.le ((h.good.top_bounds _).2.trans
    (by linarith [h.good.snug.cap]))

lemma valid : (r.printAt D i).Valid (r.u * b.κ) (B i) (D.fee i r.cap) := by
  refine ⟨h.tip,?_⟩
  intro k l _ hk hl
  exact Knot.ext ((h.active hk).1.trans (h.active hl).1.symm)

lemma award {c : (D.farm i).Crop} (hc : c.Detailed) (hd : c.dim = b.c.d)
    {ε} (loss : r.Loss D M i c ε) :
    (r.printAt D i).Award (r.u * b.κ) c (B i) (c.gross (M i) - ε) := by
  classical
  let W := r.forge.weight D (fun _ => b.c.σ • M) i
  have eq : W = M i - D.fc i r.bill := by unfold W Forge.weight; rw [h.good.total]; rfl
  let s := Finset.univ.filter fun n => c.load W n ≠ 0
  let P n := r.miss (D.look i (c.row n))
  rw [← h.good.money]
  refine Print.Award.mono (Forge.Coupon.award _ h.bound (p := r.printAt D i) (κ := b.κ)
    (fun _ => rfl) (fun _ => rfl)
    hc (s.filter fun n => ¬ P n) ?_) (mul_nonneg h.good.till.money_pos.le h.good.snug.κ_pos.le) ?_
  · intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    have ch := (h.counts c hc).detect n (Finset.mem_filter.mp hn).2
    rw [hd] at ch
    obtain ⟨hz,q⟩ := h.good.charge _ ch
    exact q (by_contra fun h => hp ⟨hz,h⟩)
  · have gross : c.gross W = c.gross (M i) := by
      rw [eq,Till.fc_def,sub_eq_add_neg,← map_neg,hc.toHonest.gross_add_cl]
    have eq' : ∑ n ∈ s, c.load W n = c.gross W :=
      Finset.sum_subset (Finset.subset_univ _) fun n hn h' =>
        by_contra fun h => h' (Finset.mem_filter.mpr ⟨hn,h⟩)
    have lost := loss (s.filter P) fun n hn => (Finset.mem_filter.mp hn).2
    rw [← eq] at lost
    rw [← gross, ← eq', ← Finset.sum_filter_add_sum_filter_not _ P]
    exact sub_le_iff_le_add'.mpr (add_le_add_left lost _)

end Scale

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste.Run
