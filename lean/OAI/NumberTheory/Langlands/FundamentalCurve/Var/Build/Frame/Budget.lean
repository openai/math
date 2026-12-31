module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Width


/-!
# Widths after lacing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable {α β : Type} [Fintype α] [Fintype β]

namespace Frame
variable (F : Frame T α β)

open Finset

def spent (j : β) := ∑ k, (F.lace j k).moment

def width : α ⊕ β → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun j ↦ (F.chip j).k - F.spent j)

lemma width_bare (c : β → Chip T α) (j) : (bare c).width (.inr j) = (c j).k := by
  simp [width, spent, bare]

lemma spread_width {j} (h : F.flags j = true) : F.width j = 1 := by
  rcases j with j|j
  · exact rfl
  change (F.chip j).many = true at h
  simp [width, spent, (F.chip j).unit h, fun k ↦ F.skip j k h]

lemma skip' (j k) (h : (F.chip k).many = true) : F.lace j k = 0 := by
  rw [← F.rev, F.skip k j h]
  simp

variable (i : Tick)

def nominal (j : F.Leaf i) := F.width j.1
def actual (j : F.Leaf i) := (F.plan i j.1).w

private lemma cost_root (k) (b) :
    cost univ (F.waves i) ⟨.inl k,b⟩ ≤ Fintype.card β * i.δ := by
  simp [cost, Leaf, fringe, Fintype.sum_sigma, waves, P]
  exact (sum_le_sum (g := fun _ ↦ i.δ) (fun x _ ↦ ((F.chip x).ray k).cheap i)).trans
    (by simp)

private lemma cost_pin (j) (b) :
    cost univ (F.waves i) ⟨.inr j,b⟩ = (F.chip j).cost i + F.spent j := by
  simp [cost, Leaf, fringe, Fintype.sum_sigma, waves, P]
  refine congrArg ((F.chip j).cost i + ·) (sum_congr rfl fun k _ ↦ ?_)
  by_cases h : (F.chip k).many = true
  · simp [F.skip' j k h]
  · simp [plan, spread, flags, h]

private def net := F.actual i - cost univ (F.waves i)

private lemma widths_bound : ∀ᶠ i in later, ∀ j : F.Leaf i,
    F.net i j ≤ F.nominal i j ∧
    F.nominal i j - F.net i j ≤ (Fintype.card β + (1:ℝ)) * i.δ := by
  filter_upwards [eventually_all.mpr (fun j ↦ (F.chip j).raw)] with i h
  rintro ⟨j|j,b⟩
  · rw [net, Pi.sub_apply,
      show F.actual i ⟨.inl j,b⟩ = F.nominal i ⟨.inl j,b⟩ from rfl, sub_sub_cancel]
    exact ⟨sub_le_self _ cost_nonneg, (F.cost_root i j b).trans (by linarith only [i.pos])⟩
  · rw [net, Pi.sub_apply, F.cost_pin]
    change (F.chip j).w i - _ ≤ (F.chip j).k - F.spent j ∧
      (F.chip j).k - F.spent j - ((F.chip j).w i - _) ≤ _
    rw [h j, ← Chip.cost]
    have := mul_nonneg (Nat.cast_nonneg (Fintype.card β)) i.pos.le
    split <;> constructor <;> linarith only [this, i.pos]

lemma vol_gap [Ready t] :
    Tendsto (fun i ↦
      t.vol univ (F.nominal i) (F.waves i) - t.rank univ (F.actual i) (F.waves i))
      later (𝓝 0) := by
  classical
  let C : ℝ := (Fintype.card β : ℝ) + 1
  let f (n : ℕ) :=
    ∑ j : MatrixVolume.Copies (MatrixVolume.counts F.flags n),
      C * ∏ k ∈ univ.erase j, max (F.width k.1) 0
  have v : t.Valid := Ready.valid
  have e (i) : t.rank univ (F.actual i) (F.waves i) =
      t.vol univ (F.net i) (F.waves i) := by rw [vol, net, sub_add_cancel]
  simp_rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) (fast f) ?_ ?_
  · filter_upwards [F.widths_bound] with i g
    exact sub_nonneg.mpr (v.vol_mono (F.sym i _) (fun j _ ↦ (g j).1))
  · filter_upwards [F.widths_bound] with i g
    refine (v.vol_sub_bound (F.sym i _) (fun _ _ ↦ le_rfl)
      (fun j _ ↦ (g j).1)).trans ?_
    unfold f; rw [sum_mul]
    refine sum_le_sum (fun j _ ↦ ?_)
    rw [mul_right_comm C]
    refine mul_le_mul_of_nonneg_right (max_le (g j).2 ?_) (prod_nonneg fun _ _ ↦ le_max_right ..)
    exact mul_nonneg (by positivity) i.pos.le

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
