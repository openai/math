module

public import OAI.NumberTheory.Langlands.OC.Rank
public import OAI.NumberTheory.Langlands.OC.Length
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.WindowBasic
import OAI.NumberTheory.Langlands.OC.Payment
import OAI.NumberTheory.Langlands.OC.SmithRaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PrintRank
import OAI.NumberTheory.Langlands.PlacesRational

/-!
Ordinary generic image rank via finite local lengths at broad widths.
The printed length differs by a bounded amount from width times
generic image rank (`PrintRank`); by the elementary divisor formula
it also differs by a bounded amount from width times limit matrix
rank, by product formula on maximal minors (`SmithRaw`).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


private theorem slope {x y c : ℝ} (h : ∀ w : ℝ, 0 ≤ w → w * x ≤ w * y + c) :
    x ≤ y := by
  by_contra! f
  obtain ⟨w,b⟩ := exists_gt (max 0 (c / (x-y)))
  obtain ⟨p,t⟩ := max_lt_iff.mp b
  have := (div_lt_iff₀ (sub_pos.mpr f)).mp t
  linarith [h w p.le]

private theorem same {x y c d : ℝ}
    (h : ∀ w : ℝ, 0 ≤ w → ∃ l, w*x - l ∈ Set.Icc 0 c ∧ (w-d)*y ≤ l ∧ l ≤ w*y) :
    x = y := by
  apply le_antisymm
  · refine slope (c := c) (fun w hw ↦ ?_)
    obtain ⟨_,⟨_,a⟩,_,b⟩ := h w hw
    linarith
  · refine slope (c := d*y) (fun w hw ↦ ?_)
    obtain ⟨_,⟨a,_⟩,b,_⟩ := h w hw
    linarith

variable [WinAPI] [PathAPI] [WireAPI] [AdeleBoxBound]

private theorem cheap {s : Scale} {B : Base} (r : Realization s B) (A C : Wire s)
    {F : LField} {v : Place F} [IsUltrametricDist v.Comp]
    {M : Mat A.space C.space F} (h : M.Admissible) (hv : (M.atPlace v).AtMost 0) :
    Tendsto (fun i ↦ ((M i).rank : ℝ) / (s.K i : ℝ) ^ A.space.grade) s.U
      (𝓝 (B.R.rank (r.map A C M).range.obj)) := by
  let f : ∀ i, SmithFactors (M.atPlace v i) := fun _ ↦ Classical.ofNonempty
  obtain ⟨c,g⟩ := (r.printable A C h hv).rank_bound
  obtain ⟨d,k⟩ := smith_bounds f h hv
  have e : B.R.rank (r.map A C M).range.obj = (smithSpace f).rank := by
    refine same (c := c) (d := d) fun w hw ↦ ?_
    have t := r.image_length 0 w A C h.grade hv (stdDiag_smith f)
    specialize g 0 w
    have eq : Arith.width 0 w = w := by simp [Arith.width, hw]
    rw [r.win_atPlace A C h hv] at t
    rw [eq] at g t
    exact ⟨_,g,k w hw _ t⟩
  rw [e]
  exact smith_tendsto_rank f

theorem proveRankAPI : RankAPI := by
  constructor
  intro s B r A C F M h
  obtain ⟨m,hm⟩ := h
  let w : FinPlace F := Classical.choice (Infinite.nonempty _)
  let v := Place.finite w
  obtain ⟨n,g,e⟩ := Divisor.exists_transfer s v (- m.coeff v)
  obtain ⟨p⟩ := Payment.exists_payment A.space g
  have q := p.budget.seq hm
  have b := q.atMost v
  rw [Divisor.coeff_add, e, neg_add_cancel] at b
  have t := cheap r A C q.admissible b
  have ep : (r.map A A p.forward).Epic := (p.iso r A).hom_epic
  rw [(r.good F).seq p.budget.admissible hm.admissible, ep.range_seq] at t
  apply t.congr
  intro i
  have k : ((p.forward.seq M) i).rank = (M i).rank := by
    refine le_antisymm (Matrix.rank_mul_le_left ..) ?_
    have z : p.back.seq (p.forward.seq M) = M := by rw [← Mat.seq_assoc, p.left, Mat.id_seq]
    exact (congrArg Matrix.rank (congrFun z.symm i)).trans_le (Matrix.rank_mul_le_left ..)
  rw [k]

end OAI.NumberTheory.Langlands.OC
