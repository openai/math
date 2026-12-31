module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Radius
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tabulate

/-! Quantitative bounds at a packet reading a seed. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

variable {I D ι : Type} {M : Machine I} [AddCommGroup D] (B : Playbill M D ι)

structure Cell (x : B.seeds.Obj) (p : B.edict.Packet) (R : ℚ) (d : ℝ) : Prop where
  live : B.roll.live x p
  width (j) : j ∈ B.edict.st.F → (B.plate x p.val).tag.width j < R
  mass : rank M B.edict.st.U (B.grove.sheet x).box *
    rank M B.edict.st.U p.val.box < d

structure Bank (R : ℚ) (b : ℝ) : Prop where
  size : 0 ≤ R
  coef : 0 ≤ b
  reserve : Reserve B.edict.st M R b
  sight : B.reader.Sight B.edict.st.U

variable {B} {n} (P : B.Stocked n) {x : B.seeds.Obj} {p : B.edict.Packet}
    {c : Sun M}

include P

lemma roll_glimmer (live : B.roll.live x p)
    (go : B.edict.program.Go false p.val p.val (c.glimmer _)) :
    B.roll.map x (B.edict.program.arrow p p (c.glimmer _)) =
      B.reader.map (B.plate x p.val) (B.plate x p.val) (c.glimmer _) := by
  let t := B.context x
  have h : t.domain B.edict B.edict.head p := ⟨P.use x p, live⟩
  refine ((P.verified.proper (P.context x)).arrow h h go).trans ?_
  unfold Reader.raw
  rw [Sun.wl_glimmer]
  rfl

variable {R : ℚ} {b d δ : ℝ} (bank : B.Bank R b) (cell : B.Cell x p R d)
include bank cell

namespace Cell

lemma small : M.SmallWire B.edict.st.U (B.plate x p.val).box (b*d) := by
  have a := P.context x
  have q : B.edict.loom.OK _ := p.ok
  exact (a.marked_mul q.toParcel (P.use x p)).small
    (a.hasMass.mul q.toParcel)
    bank.reserve
    (P.basic.heading.bright cell.live).1.nonneg cell.width
    bank.size bank.coef cell.mass

lemma len_le :
    len _ (B.roll.obj x p) ≤ b*d :=
  bank.sight (B.plate x p.val) _ (small P bank cell)

lemma defect_le
    (v : B.reader.Visible B.edict.st.U c δ)
    (go : B.edict.program.Go false p.val p.val (c.glimmer _)) :
    len _ (B.roll.obj x p) -
      (len _).rk (B.roll.map x (B.edict.program.arrow p p (c.glimmer _))) ≤
        δ * (b*d) := by
  rw [roll_glimmer P cell.live go]
  exact v _ _ (small P bank cell)

end Cell

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
