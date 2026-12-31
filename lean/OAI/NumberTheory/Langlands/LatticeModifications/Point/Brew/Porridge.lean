module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew.Potage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gain
import Mathlib.Tactic.Ring

/-!
Count the energy charge from potage on a crop. Only loss:
gate turned off despite full-tie, hence high-reach.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew
open Wall AG Insertion Filter

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I}
  {J : Type*} [LinearOrder J] [Fintype J] {Z : Type*}
  (b : Brew Z w f J)
  {R : Roster} {S : Shape R} (D : Till S Z) (i : D.Stage)

def Waste (z : Z) :=
  b.gate z = 0 ∧ ∃ n, w.F.dim n = 0 ∧ b.k.u ≤ w.reach (b.π z) n

/-- Waste measured in crop-load. -/
def Loss (L : B → D.Horizon) (c : (D.farm i).Crop) (r : ℝ) :=
  ∀ s : Finset c.ι, (∀ j ∈ s, b.Waste (D.look i (c.row j))) →
    ∑ j ∈ s, c.load ((b.horizon L) i - D.fc i b.top) j ≤ r

private lemma cover_bill {α β : Type*} [Fintype α] [Fintype β] (μ : α → ℝ)
    (good : β → α → Prop) (bad : α → Prop) (r : ℝ)
    (m : ∀ i, 0 ≤ μ i) (cover : ∀ i, μ i ≠ 0 → bad i ∨ ∃ j, good j i)
    (cap : ∀ s : Finset α, (∀ i ∈ s, bad i) → ∑ i ∈ s, μ i ≤ r) :
    ∃ s : β → Finset α, (∑ i, μ i) - r ≤ ∑ j, ∑ i ∈ s j, μ i ∧
      ∀ j, ∀ i ∈ s j, good j i := by
  classical
  refine ⟨fun j => Finset.univ.filter (good j),sub_le_iff_le_add.mpr ?_,fun _ _ h =>
    (Finset.mem_filter.mp h).2⟩
  apply le_trans _ (add_le_add le_rfl
    (cap (Finset.univ.filter bad) fun i h => (Finset.mem_filter.mp h).2))
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have g (j) (_ : j ∈ Finset.univ) : 0 ≤ (if good j i then μ i else 0) :=
    ite_nonneg (m i) le_rfl
  split
  · exact le_add_of_nonneg_left (Finset.sum_nonneg g)
  · rw [add_zero]
    by_cases h : μ i = 0
    · exact h.trans_le (Finset.sum_nonneg g)
    obtain ⟨j,x⟩ := (cover i h).resolve_left ‹_›
    simpa [x] using Finset.single_le_sum g (Finset.mem_univ j)

variable {b D i} {L : B → D.Horizon} {M : Drink I J → D.Horizon}

theorem Funds.worth (h : b.Funds L M) :
    ∀ᶠ i in D.filter, ∀ c : (D.farm i).Crop, c.Detailed → w.F.r ≤ c.dim → ∀ r,
    b.Loss D i L c r →
    (b.pot D i).Worth (fun d => M d i) (b.credit D) c (c.gross (b.horizon L i) - r) := by
  have g := h.toWellMade.good
  filter_upwards [g.counts h.valid,h.valid.fine,eventually_all.mpr fun d =>
    (h.toWellMade.coupon (h.dom d)).book g h.valid] with i count fine book c hc dim r loss
  let K := b.F.weight D (b.batch L) i
  have e : K = b.horizon L i - D.fc i b.top := by
    rw [WellMade.weight fine]; rfl
  have e' : c.gross (b.horizon L i) = c.gross K :=
    (congrArg c.gross (sub_add_cancel _ _).symm).trans
      ((hc.toHonest.gross_add_cl (b.horizon L i - D.fc i b.top)
        (D.fee i b.top)).trans (congrArg c.gross e.symm))
  rw [e']
  let row (j) := D.look i (c.row j)
  obtain ⟨s,total,mem⟩ := cover_bill (c.load K)
    (fun d j => (b.cup d).Eligible (row j)) (fun j => b.Waste (row j)) r
    ((count c hc).nonneg hc.toHonest) (by
      intro j ne
      obtain ⟨d,t,q⟩ := serves (b := b) (dim.trans ((count c hc).detect _ ne))
      rcases (h.localize (row j)).eq_or_lt with eq|gt
      · obtain ⟨n,x,y⟩ := t.far
        exact .inl ⟨eq.symm,n,x,(le_mul_of_one_le_left b.k.money.le (b.range d).1).trans y⟩
      · exact .inr ⟨d,q gt⟩) (by rw [e]; exact loss)
  refine ⟨fun d => ∑ j ∈ s d, c.load K j,total, fun d t ht δ p q => ?_⟩
  simp only [pot,Tip.lower_map, Tip.upper_map]
  apply le_trans _ ((book d).gain c hc _ (mem d) ht p q)
  unfold credit
  change _ ≤ t * _ * (_ * b.m.credit d * _ * ∑ j ∈ s d, c.load K j)
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew