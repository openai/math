module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Dialtone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Knob
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellCol
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellRoom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.BoxPrice

/-!
# A fully equipped cell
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

variable {X Y X' Y' : Raw U R}

/-- A packet and stud on a box tucked inside the requested cell (`L`). -/
def Button (s : Sheet r.stage X) (q : Socket Y) (o : Port D q.base) (L : RelA X Y)
    (x : M.Probe s.slot) (f : s.slot → Dial M I G) : Prop :=
  ∃ a u, t.Bridges s q o a u ∧ ContainsCell s L u.rel ∧ t.Bent (w := s.w) x a f

variable {t} {s : Sheet r.stage X} {q : Socket Y} {o : Port D q.base}
variable {L : RelA X Y} {x : M.Probe s.slot} {f : s.slot → Dial M I G}

lemma Button.zero (h : t.Button s q o L x f) : (t.output q o).d L.range = 0 := by
  obtain ⟨_,_,B,C,_⟩ := h
  rw [← C.range]
  exact B.payouts.1

lemma Button.white (h : t.Button s q o L x f) : q.White L.range := by
  obtain ⟨_,_,B,C,_⟩ := h
  rw [← C.range]
  exact B.white_range

lemma Button.reads (h : t.Button s q o L x f) (j) : (f j).Reads U π (x j) := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact h.reads _

lemma Button.cold (h : t.Button s q o L x f) (mi : s.inc.Monic) (K : Sb Y) :
    q.White (K ⊓ L.range) ↔ b.IsClear (s.inc.push (L.pull K)) := by
  obtain ⟨_,_,B,C,_⟩ := h
  have w (J) (hj : s.reg J) : (Socket.room b s.w s.E).White (s.inc.push J) :=
    (Socket.white_room ..).mpr (t.ready.clear hj)
  erw [← C.range, B.clear, ← Socket.white_room]
  constructor
  · intro hj
    rw [← C.exte,Mor.push_sup]
    exact hj.sup (w _ C.large.lo)
  · intro hj
    erw [C.intr,mi.push_inf]
    exact (w _ C.small.hi).inf hj

omit [U.CI] in
private lemma belt {L : RelA X Y} (mi : s.inc.Monic) (c : Cell s L) (K) (k : K ≤ L.range) :
    rk (s.inc.push (L.pull K)) - rk (s.inc.push (L.pull ⊥)) = rk K := by
  have h (J) : rk (s.inc.push J) = rk J := (len _).sb_push_monic mi J
  let v : Belt L.range := ⟨K,bot_le,k⟩
  rw [h,h,RelA.pull_bot]
  exact (Belt.size c.single rfl v).trans (Belt.ranks v)

omit [Serre.Available.{0}] in
private lemma shift (a b : EReal) (m u v n : ℝ) (h : u - v = n) :
    a + ↑(m*u) - (b + ↑(m*v)) = a - b - ↑(n * -m) := by
  simp only [show ∀ x y : EReal, x - y = x + -y from fun _ _ => rfl]
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
  change a + _ + (-b + -((m*v : ℝ) : EReal)) = _
  rw [add_add_add_comm,← EReal.coe_neg,← EReal.coe_add,← EReal.coe_neg,← h,
    show m*u + -(m*v) = -((u-v)* -m) by ring]

lemma Button.emit (h : t.Button s q o L x f) (mi : s.inc.Monic) :
    ∃ d : r.stage.Deg s.w s.E, H.Here x d ∧ t.bench.Scores f d ∧ ∃ slope : ℝ,
      ∀ K, K ≤ L.range →
      (t.output q o).d K =
        d (s.inc.push (L.pull K)) - d (s.inc.push (L.pull ⊥)) - ↑(rk K * slope) := by
  obtain ⟨a,u,B,C,r⟩ := h
  obtain ⟨d,j,g,m,e⟩ := r.score s.E
  refine ⟨d,j,g,-m,fun K hk => ?_⟩
  rw [← C.range] at hk
  have w := B.payouts.2 K
  erw [inf_eq_left.mpr hk,e,e,shift _ _ _ _ _ _ (belt mi C.small _ hk),RelA.pull_bot,
    C.price mi j] at w
  rw [RelA.pull_bot]
  exact w

variable [Abel N] [Measured N] [Booth r.stage]

lemma Button.pair {s' : Sheet r.stage X'} {q' : Socket Y'} {o' : Port D q'.base}
    {L' : RelA X' Y'} {x' : M.Probe s'.slot} {f' : s'.slot → Dial M I G}
    (h : t.Button s q o L x f) (k : t.Button s' q' o' L' x' f')
    (ho : o.Valid) (ko : o'.Valid) (hs : Board s) (ks : Board s') :
    t.Button (s.tensor s') (q.tensor q') (o.tensor o') (lexCell L L')
      (Sum.elim x x') (Sum.elim f f') := by
  obtain ⟨_,_,B,C,h⟩ := h
  obtain ⟨_,_,B',C',k⟩ := k
  exact ⟨_,_,t.bridges_tensor B B' ho ko h.valid k.valid,C.tensor hs ks C',h.pair k⟩

lemma Button.col (h : t.Button s q o L x f) (ho : o.Valid) (hs : Board s) (c : Col) :
    t.Button (s.col c) (q.col c) (o.col c) (copyRel c L) x f := by
  obtain ⟨_,_,B,C,h⟩ := h
  refine ⟨_,_,t.bridges_col B ho c,?_,h⟩
  rw [Tab.col_rel]
  exact C.col hs c

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
