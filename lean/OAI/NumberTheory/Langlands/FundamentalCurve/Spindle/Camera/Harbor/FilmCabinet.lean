module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Exhibit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmStudio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Radio
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FrostSight
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmMoney

/-!
# Cabinet receives Film
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}


open ArithmeticIntersections
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct (TimeGroup G)}
variable {J : Type} {V : UFrame J} [V.CI]
variable {Y : Clear V R}

namespace Camera.Harbor
variable {a : Camera U Λ H} (p : a.Harbor (amber V R Y))
variable {k : Cabinet D M Y} {gain' : TimeGroup G → M.Mat}
variable {P : ∀ w E, Sb (S.room w E) → Prop}

omit [TopologicalSpace G] [V.CI] in
private lemma listen {w : Tree} {c} {r : w.pos → Port D Y} {b : a.latticeCosts w c}
    (h : Broadcast p.exhibit r b) :
    p.Listening b (Cabinet.price w c r) := ⟨h.upper,h.attain⟩

variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

lemma receive (clr : ∀ W E u, S.Regular W E u → P W E u)
    (h : Radio p.exhibit k a.band H gain' P) :
    k.Valid p.studio gain' := by
  have ice w c : p.Ice P (fun K => ClearCut ((compare Y w c).hom.push K)) := h.frost ..
  refine ⟨fun hr => (ice ..).clear clr hr,h.valid,h.cost,?_,?_⟩
  · intro w c e x r g
    obtain ⟨b,d,s,f,m⟩ := h.offer w c e x r g
    have t : Song ⟨d,e,f⟩ x b := s
    exact ⟨(p.listen m).nonpos t,fun K hr => ((p.listen m).realize t hr).trans
      (congrArg _ (p.price_phase hr ⟨d,e,f⟩ x))⟩
  · intro w c e x r r' g A B ha hb z K box clean strict u cap
    obtain ⟨b,b',s,s',m,m',op⟩ := h.duo w c e x r r' g
    have t : Song (still U e) x b := s
    obtain ⟨y,rfl,hy⟩ := through_pair t (p.listen m) s' (p.listen m') op (ice w c)
      ha hb (K := K) (z := z) ⟨box,fun _ l n => (strict _ l n).1⟩
      ⟨box,fun _ l n => (strict _ l n).2⟩ clean
    rw [Cabinet.ask,sub_eq_add_neg]
    refine (add_le_add ((p.listen m).constrain t hy ha hb box z u cap) le_rfl).trans_eq ?_
    rw [← EReal.coe_neg,← EReal.coe_add,add_neg_cancel_right]

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
