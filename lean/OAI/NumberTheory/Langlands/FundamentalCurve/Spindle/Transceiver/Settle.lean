module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Button
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grid
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Peel
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoxPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Buttons placed on a whole sheet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith Mirror
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {X Y X' Y' : Raw U R} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

structure Settle (s : Sheet r.stage X) (g : Grading X Y ι) (q : Socket Y) (o : Port D q.base)
    (x : M.Probe s.slot) (f : ι → s.slot → Dial M I G) : Prop where
  board : Board s
  valid : o.Valid
  deg : (t.output q o).deg = 0
  buttons (i) : t.Button s q o (g.cut i) x (f i)

private lemma mic_check (L : t.A.Form Y) : ∃ d : Degree (Sb Y), ∀ K, d K = L.d K := by
  let : t.A.Compatible := t.compat
  exact ⟨L.rep.degree,fun _ => rfl⟩

variable {t} {s : Sheet r.stage X} {g : Grading X Y ι} {q : Socket Y}
  {o : Port D q.base} {x : M.Probe s.slot} {f : ι → s.slot → Dial M I G}

namespace Settle
variable (h : t.Settle s g q o x f)
include h

lemma grid : ∃ j : Grid s g, j.Sound H x ∧ (∀ K, j.d K = (t.output q o).d K) ∧
    ∀ i, t.bench.Scores (f i) (j.h i) := by
  obtain ⟨d,e⟩ := mic_check t (t.output q o)
  choose k u v w using fun i => (h.buttons i).emit h.board.monic
  have z i : d (g.split.block i) = 0 := by rw [e,← g.range]; exact (h.buttons i).zero
  refine ⟨⟨d,k⟩,⟨u,?_,z,BoxPrice.split d g.split ?_ z⟩,e,v⟩
  · intro i
    obtain ⟨r,c⟩ := w i
    exact ⟨r,fun K le => (e _).trans (c K (by rw [g.range]; exact le))⟩
  · erw [e,Form.d_top,h.deg,EReal.coe_zero]

lemma frost : Frost s g b.IsClear q.White where
  inf := Socket.White.inf
  sup := Socket.White.sup
  part B := by
    induction B, B.toFinite using Set.Finite.induction_on with
    | empty => rw [g.split.part_empty]; exact q.bot
    | @insert i B _ _ ih =>
      rw [← Set.singleton_union,g.split.part_union]
      exact (show q.White (g.split.block i) from by rw [← g.range]; exact (h.buttons i).white).sup ih
  taps K hK := by
    constructor
    · intro k i
      exact ((h.buttons i).cold h.board.monic K).mp (k.inf (h.buttons i).white)
    · intro p
      have v (B) : q.White (K ⊓ g.split.part B) := by
        induction B, B.toFinite using Set.Finite.induction_on with
        | empty => rw [g.split.part_empty,inf_bot_eq]; exact q.bot
        | @insert i B _ _ ih =>
          rw [← Set.singleton_union,hK.part_union]
          refine (show q.White (K ⊓ g.split.block i) from ?_).sup ih
          rw [← g.range]
          exact ((h.buttons i).cold h.board.monic K).mpr (p i)
      simpa using v Set.univ

variable [Abel N] [Measured N] [Booth r.stage]

lemma pair {s' : Sheet r.stage X'} {g' : Grading X' Y' κ} {q' : Socket Y'} {o' : Port D q'.base}
    {x' : M.Probe s'.slot} {f' : κ → s'.slot → Dial M I G}
    (k : t.Settle s' g' q' o' x' f') :
    t.Settle (s.tensor s') (g.tensor g') (q.tensor q') (o.tensor o') (Sum.elim x x')
      (fun i => Sum.elim (f (ofLex i).1) (f' (ofLex i).2)) where
  board := h.board.tensor k.board
  valid := t.law.tensor h.valid k.valid
  deg := by
    erw [t.output_tensor q q' _ _ h.valid k.valid,Form.deg_tensor,
      h.deg,k.deg,zero_mul,mul_zero,add_zero]
  buttons i := (h.buttons _).pair (k.buttons _) h.valid k.valid h.board k.board

lemma col (c : Col) : t.Settle (s.col c) (c.grade g) (q.col c) (o.col c) x f where
  board := h.board.col _
  valid := t.law.col h.valid _
  deg := t.col_top q o h.valid h.deg _
  buttons i := by
    rw [copyRel.grade]
    exact (h.buttons i).col h.valid h.board _

end Settle

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
