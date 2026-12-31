module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slice.Tank

/-!
# Coefficient extraction after actual push
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  (c : S.Center)

open Slice

def printRun (e : c.profile.Aux → ℕ) : A c.loft :=
  ∏ i, c.panels ⟨c.i,.inr i⟩ ^ e i

abbrev spool := c.profile.castVelvet c.a R.k

/-- The projection onto top auxiliary powers, expressed by operational push. -/
structure Printed : Prop where
  flag : BProper c.carpet.toPt
  ambient : BProper c.loft.toPt
  marker (z : c.Quill) : BProper (c.trim z).C.toPt
  proper : BProper c.spool
  top (e) :
    flood c.spool (soak (flatOp _) (c.printRun e)) =
      if e = c.profile.dim then flatOp _ else 0

omit [Good (pt R.k)] [TileOrientation R.p R.k R.n R.E] in
lemma print_mul (e e') :
    c.printRun e * c.printRun e' = c.printRun (e + e') := by
  unfold printRun
  simp only [Pi.add_apply,pow_add, Finset.prod_mul_distrib]

variable {c} {z : c.Quill} {q : c.Ink}

omit [Good (pt R.k)] [TileOrientation R.p R.k R.n R.E] in
lemma Printed.pressed (d : c.Printed) {e} (he : e ≤ c.profile.dim)
    (ink) :
    flood c.spool
      (soak (soak (flatOp _) (c.quilt ink)) (c.printRun (c.profile.dim - e))) =
    soak (flatOp _) (ink e) := by
  let pad i := soak (flatOp _) (A.pull c.spool (ink i) * c.printRun i * c.printRun (c.profile.dim - e))
  rw [soak_soak d.ambient.rep, quilt, Finset.sum_mul, map_sum, map_sum]
  have every i : flood c.spool (pad i) =
      if i = e then soak (flatOp _) (ink i) else 0 := by
    have iff : i + (c.profile.dim - e) = c.profile.dim ↔ i = e := by
      have sum : e + (c.profile.dim - e) = c.profile.dim :=
        funext fun t => Nat.add_sub_of_le (he t)
      simpa only [sum] using
        (add_left_inj (c.profile.dim - e) (b := i) (c := e))
    unfold pad
    rw [mul_assoc, c.print_mul,mul_comm (A.pull _ _), ← soak_soak d.ambient.rep,
      ← soak_flood d.flag.rep d.proper, d.top]
    simp only [iff]
    split
    · rfl
    · simp
  change ∑ i ∈ _, flood c.spool (pad i) = _
  simp_rw [every]
  simp [he]

variable [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

lemma Writer.inkFlow [ProperCancel (Space R.k)] (w : c.Writer z q) (d : c.Printed) {e}
    (he : e ≤ c.profile.dim) :
    flood (c.pleat z)
      (soak (flatOp _) (c.curl z (c.profile.dim - e))) =
    soak (flatOp _) (w.ink e) := by
  have incl : BProper (c.trim z).ι := proper_via (d.marker _) d.ambient rfl
  have eq : flood (c.trim z).ι (flatOp _) = soak (flatOp _) (c.quilt w.ink) :=
    w.graph.symm
  rw [pleat, ← flood_comp d.flag.rep incl d.proper]
  change flood _ (flood _ (soak _ (A.pull _ (c.printRun _)))) = _
  rw [← soak_flood d.ambient.rep incl, eq]
  exact d.pressed he _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
