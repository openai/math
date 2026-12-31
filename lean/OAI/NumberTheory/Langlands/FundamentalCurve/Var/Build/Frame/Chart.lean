module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Budget


/-!
# Shifted frame matrices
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

def crossing (i : Option Tick) (j : β) (k : α) : T.M.Mat :=
  i.elim ((F.chip j).ray k).tip ((F.chip j).ray k).q

def side (i : Option Tick) : α ⊕ β → α ⊕ β → T.M.Mat
  | .inl _, .inl _ => 0
  | .inl k, .inr j => F.crossing i j k
  | .inr j, .inl k => star (F.crossing i j k)
  | .inr j, .inr k => T.coord (F.lace k j)

open Classical in
/-- Matrix in shifted coordinates. none: limit. -/
def chart (i : Option Tick) : Sq T.M.n (α ⊕ β) :=
  Matrix.of fun j k ↦
    if j = k then 1 + diagVal T.a (F.width j - 1) else (F.side i j k).val

variable (i : Option Tick)

lemma center (j) : F.chart i j j = 1 + diagVal T.a (F.width j - 1) := by
  simp [chart]

lemma off {j k} (n : j ≠ k) : F.chart i j k = (F.side i j k).val := by
  simp [chart, n]

lemma chart_herm : Herm T.M.A (F.chart i) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro j k
    by_cases h : j = k
    · subst k; rw [center]; simp [diagVal]
    · rw [off _ _ (Ne.symm h), off _ _ h, ← ModeAlg.Mat.val_star]
      apply congrArg
      rcases j with j|j <;> rcases k with k|k <;> simp [side, ← T.coord_rev, F.rev]
  · intro j k
    by_cases h : j = k
    · subst k; rw [center]
      exact add_mem (one_mem _) (T.M.A.smul_mem (one_mem _) _)
    · rw [off _ _ h]
      exact ModeAlg.Mat.property _

lemma limit_chart :
    Tendsto (fun i ↦ F.chart (some i)) later (𝓝 (F.chart none)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases h : j = k
  · subst k; simp [center]
  simp_rw [off _ _ h]
  apply ModeAlg.Mat.continuous_val.tendsto _ |>.comp
  rcases j with j|j <;> rcases k with k|k
  · exact tendsto_const_nhds
  · exact ((F.chip k).ray j).tendsto
  · exact ((F.chip j).ray k).tendsto.star
  · exact tendsto_const_nhds

lemma same_chart (h : ∀ j k, ((F.chip j).ray k).Static) (i : Tick) :
    F.chart (some i) = F.chart none := by
  have e (j k) : F.crossing (some i) j k = F.crossing none j k := h j k i
  ext j k : 1
  by_cases h : j = k
  · subst k; simp [center]
  rw [off _ _ h, off _ _ h]
  rcases j with _|_ <;> rcases k with _|_ <;> simp only [side, e]

lemma wave_entry (i : Tick) (j k) :
    T.coord (F.P k j i) =
      (Real.sqrt (F.plan i j).count * Real.sqrt (F.plan i k).count)⁻¹ •
      F.side (some i) j k := by
  rcases j with j|j <;> rcases k with k|k
  · simp [P, side]
  · rw [mul_comm]; exact ((F.chip k).ray j).coord i
  · rw [P, T.coord_rev, side, p, Ray.coord, star_smul, star_trivial]; rfl
  · rw [P, side]
    by_cases hj : (F.chip j).many = true
    · simp [F.skip' k j hj]
    by_cases hk : (F.chip k).many = true
    · simp [F.skip k j hk]
    simp [plan, spread, flags, hj, hk]

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
