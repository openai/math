module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.RoundRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Sides


/-!
# Old rows and new-cell budget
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
variable [Ready t] [Serre.Available.{0}]

variable {J : Type} [Fintype J]

namespace Round
open Sum Classical
variable {C : Coin T J} (r : Round C)

open MatrixVolume

def old : r.m.rows → r.rows := Sum.map id inl
def fresh : r.w.pos × J → r.rows := inr ∘ inr

lemma old_width (j) : r.frame.width (r.old j) = (base r.m).width j := by
  cases j with
  | inl => rfl
  | inr =>
    simp [old, Frame.width, base, Frame.bare, Frame.spent, frame, lace,cells]

lemma old_entry (j k) :
    r.frame.chart none (r.old j) (r.old k) = (base r.m).chart none j k := by
  by_cases h : j = k
  · subst k; rw [Frame.center,Frame.center,r.old_width]
  have n : r.old j ≠ r.old k := by
    cases j <;> cases k <;> simp [old] at * <;> assumption
  rw [Frame.off _ _ n,Frame.off _ _ h]
  cases j <;> cases k <;> rfl

lemma fresh_spent (i) (j : J) :
    r.frame.spent (.inr (i,j)) = toll C.intra j +
      (if r.σ i = i then 0 else toll C.cross j) := by
  simp [Frame.spent,cells,frame,lace,Fintype.sum_prod_type,thread]
  let z := if r.σ i = i then 0 else toll C.cross j
  calc
    _ = ∑ x, ((if i = x then toll C.intra j else 0) + if r.σ i = x then z else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : i = x
      · subst x; by_cases e : r.σ i = i <;> simp [e,z,toll]
      by_cases e : r.σ i = x
      · subst x; simp [h,z,Ne.symm h,toll]
      simp [h,e]
    _ = _ := by simp [Finset.sum_add_distrib,z]

lemma fresh_crossing (i) (j) (k) :
    r.frame.crossing none (.inr (i,j)) k =
      (if k = r.f i then ((C.pin j).ray ()).tip else 0) := by
  change ((C.mount j (r.f i)).ray k).tip = _
  rw [Coin.mount]
  split
  · subst k
    exact congrArg Ray.tip ((C.pin j).place_at _ ())
  · rename_i n
    rw [Chip.place_off]
    · rfl
    · exact fun ⟨_,e⟩ ↦ n e.symm

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
