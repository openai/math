module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Atlas


/-!
# Expanding a chart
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

open MatrixVolume
open Classical

def sheet (i : Tick) : Sq T.M.n (F.Leaf i) :=
  leaves T.a (fun j ↦ (F.plan i j).count) (F.chart (some i))

variable (i : Tick)

private lemma count_one {j} (h : F.flags j ≠ true) : (F.plan i j).count = 1 := by
  simp [plan, spread, h]

lemma atlas : Atlas T (F.nominal i) (F.waves i) (F.sheet i) := by
  constructor
  · intro j
    simp only [sheet, leaves, base, nominal, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply_eq, center, add_sub_cancel_left]
    by_cases h : F.flags j.1 = true
    · simp [F.spread_width h, diagVal]
    · rw [count_one _ _ h]
      simp [diagVal, sub_div, sub_smul]
  · rintro ⟨j,a⟩ ⟨k,b⟩ n
    rw [sheet, leaves, base, Matrix.add_apply]
    simp only [Matrix.diagonal_apply, ite_eq_right (Ne.symm n), zero_add, Matrix.of_apply, Matrix.sub_apply, waves]
    by_cases e : k = j
    · subst k
      have h : F.flags j = true := by
        by_contra l
        have := F.count_one i l
        have : a = b := Fin.ext (by omega)
        exact n (by rw [this])
      have z : F.P j j i = 0 := by cases j <;> simp [P, F.diag]
      simp [z, center, F.spread_width h, diagVal]
    · rw [off _ _ e]
      simp only [Matrix.one_apply, ite_eq_right e, sub_zero]
      exact congrArg ModeAlg.Mat.val (F.wave_entry i k j)

open Finset

def price := T.V.mix T.a F.flags (F.chart none)

lemma nominal_lim :
    Tendsto (fun i ↦ t.vol univ (F.nominal i) (F.waves i)) later (𝓝 F.price) := by
  refine (T.mixed.limit F.flags
    (Eventually.of_forall fun _ ↦ F.chart_herm _)
    F.limit_chart n_large).congr (fun i ↦ ?_)
  exact (F.atlas i).read (F.sym ..) (fun _ _ ↦ F.pureP ..)

variable [Ready t]

lemma actual_lim :
    Tendsto (fun i ↦ t.rank univ (F.actual i) (F.waves i)) later (𝓝 F.price) := by
  simpa using F.nominal_lim.sub F.vol_gap

variable [Serre.Available.{0}]
    {X : World R clock} {b : Board T.d (α ⊕ β) X}

lemma measure (g : b.Good F.plan) :
    rk (b.eval (Rule.graph F.P)) = F.bonus * F.price := by
  refine tendsto_nhds_unique
    ((F.shelter g).rank (by rw [F.split]; exact inf_le_left))
    ((F.bonus_lim.mul F.actual_lim).congr (fun i ↦ ?_))
  rw [Board.raw, (g.fit i).graph,
    (g.fit i).separate.rk_sec Ready.valid, (g.fit i).extra, (g.fit i).widths]
  rfl

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
