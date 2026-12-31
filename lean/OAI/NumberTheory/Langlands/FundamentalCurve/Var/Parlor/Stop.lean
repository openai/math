module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Bounce
public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Prefix bound with clear endpoints
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
namespace Parlor

variable [MetricSpace L] [RankMetric L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable {Y Z : M.Sq ι} {β : L}
variable (v : V.Resident)
include v

lemma strict_zero {φ} (f : P.Hire 0 φ)
    {a b} (ca : P.Clear a) (cb : P.Clear b) (h : a ≤ b) (t : ℝ) fa fb :
    P.Clear (((φ.slice h fa fb).hn.gt t).val) := by
  have z {x} (c : P.Clear x) : φ x = 0 := by
    rw [c.hire v f]; simp [glow]
  have n : (φ.slice h fa fb).Neutral := by
    constructor
    · intro y
      rw [Degree.slice_apply,z ca,sub_zero]
      exact f.nonpos _
    · rw [Degree.slice_apply,RankIcc.val_top,z ca,z cb,sub_zero]
  rw [n.hn_eq_zero,Score.zero_def,Score.gt_constant]
  split
  · exact cb
  · exact ca

omit v [CutOK L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
lemma clamp {a b : L} (h : a ≤ b) (p : RankIcc h) (y : L) :
    dist p.val ((y ⊓ b) ⊔ a) ≤ dist p.val y := by
  have k := dist_sup_add_dist_inf p.val a (y ⊓ b) a
  rw [dist_self,sup_eq_left.mpr p.lower] at k
  have l := dist_sup_add_dist_inf p.val b y b
  rw [dist_self,inf_eq_left.mpr p.upper] at l
  exact ((le_add_of_nonneg_right dist_nonneg).trans k).trans
    (by rw [add_zero]; exact (le_add_of_nonneg_left dist_nonneg).trans (by simpa using l))

lemma stop {x φ ψ z} (f : P.Hire x φ) (bounce : x ≠ 0 → P.Bounce φ ψ z)
    {a b} (ca : P.Clear a) (cb : P.Clear b)
    (h : a ≤ b) (t : ℝ) fa fb ga gb {ε : ℝ} (he : 0 < ε) :
    let p := (φ.slice h fa fb).hn.gt t
    let q := (ψ.slice h ga gb).hn.gt t
    ∃ y : RankIcc h, P.Clear y.val ∧
      dist p.val y.val ≤ dist p.val z + dist q.val z + ε := by
  intro p q
  by_cases hx : x = 0
  · subst x
    exact ⟨p, strict_zero v f ca cb h t fa fb, by rw [dist_self]; positivity⟩
  obtain ⟨y,c,d⟩ := (bounce hx).bound ca.seen cb.seen h t fa fb ga gb he
  exact ⟨⟨_, le_sup_right,sup_le inf_le_right h⟩, ((c.clear v).inf cb).sup ca,
    (clamp h p y).trans d⟩

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
