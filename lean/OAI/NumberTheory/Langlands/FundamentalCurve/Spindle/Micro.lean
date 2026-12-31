module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Range
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol
import OAI.NumberTheory.Langlands.BipSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.SSQProd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor

/-!
# Segment micro-tools
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open ArithmeticIntersections Var Arith
open scoped Ac
namespace Micro

variable {R : Arith} {X Y Z W : R.G}
variable {L : Form X} {M : Form Y}

variable {A B : R.G} {i : Mor A X} {g : Mor A Y}

/-- Saturated segment via a span. -/
def Spans (L : Form X) (M : Form Y) (i : Mor A X) (g : Mor A Y) : Prop :=
  ∃ hi hg, L.Segment M (.span i g hi hg)

lemma Spans.reframe (h : Spans L M i g) (e : IsoA X Z) :
    Spans (L.reframe e) M (i ≫ₐ e.hom) g := by
  obtain ⟨hi,hg,h⟩ := h
  have r := Form.segment_reframe (L.reframe e) e.symm
  rw [← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl] at r
  refine ⟨hi.seq e.hom_monic,hg,?_⟩
  have eq :
      Sq.span (i ≫ₐ e.hom) g (hi.seq e.hom_monic) hg =
      (Sq.epi e.symm.hom e.symm.hom_epic).seq (.span i g hi hg) := by
    ext x y
    simp [Sq.span_has, Sq.seq_has,Sq.epi_has]
    refine exists_congr fun _ => and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h]
      simp
    · rw [h]
      simp
  rw [eq]
  exact r.seq h

variable {N : Form Z} {Q : Form W} {j : Mor B Z} {v : Mor B W}

lemma Spans.tensor (h : Spans L M i g) (k : Spans N Q j v) :
    Spans (L.tensor N) (M.tensor Q) (i ⊗ₐ j) (g ⊗ₐ v) := by
  obtain ⟨hi,hg,h⟩ := h
  obtain ⟨hj,hv,k⟩ := k
  have s := h.tensor k
  rw [Sq.tensor_span] at s
  exact ⟨_,_,s⟩

lemma Spans.bip (h : Spans L M i g) (k : Spans N Q j v) :
    Spans (L.bip N) (M.bip Q) (bip.map i j) (bip.map g v) := by
  obtain ⟨hi,hg,h⟩ := h
  obtain ⟨hj,hv,k⟩ := k
  refine ⟨bip.monic_map hi hj,bip.epic_map hg hv,?_⟩
  rw [← Sq.prod_span (hi := hi) (hp := hg) (hi' := hj) (hp' := hv) rfl rfl]
  exact h.bip k

lemma Spans.left (h : Spans L M i g) : i.Monic := h.choose
lemma Spans.right (h : Spans L M i g) : g.Epic := h.choose_spec.choose
lemma Spans.segment (h : Spans L M i g) :
    L.Segment M (.span i g h.left h.right) := h.choose_spec.choose_spec

lemma Spans.price (h : Spans L M i g) (K : Sb Y) :
    L.d (i.push (g.pull K)) - L.d (i.push (g.pull ⊥)) = M.d K := by
  rw [← Sq.span_pull h.left h.right,← Sq.span_pull h.left h.right,
    h.segment.d_pull K]
  change L.d _ + _ - L.d (Sq.span i g h.left h.right).lo = _
  rw [← EReal.coe_toReal (L.d_ne_top _) h.segment.lo, EReal.add_sub_cancel_left]

variable {i : Mor Y X}

lemma Spans.price_push (h : Spans L M i (aid Y)) (K : Sb Y) :
    L.d (i.push K) = M.d K := by
  simpa only [Mor.aid_pull,Mor.push_bot,Form.d_bot,sub_zero] using h.price K

end Micro

open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

lemma quiet_pair (E F : N) :
    (t.quiet (bip E F)).reframe (r.stage.amp.bipIso E F) = (t.quiet E).bip (t.quiet F) := by
  change (t.hush _).reframe ((b.amp.toAF.seq (amber U R).toAF).bipIso E F) = _
  erw [AF.seq_bipIso,amber_bip,IsoA.trans_refl,t.hush_reframe]
  exact t.hush_bip ..

lemma sound_pair {w : Ctx Noise} (a : Port D (Base b w)) (E F : N) :
    (t.sound a (bip E F)).reframe ((r.stage.table w).bipIso E F) =
      (t.sound a E).bip (t.sound a F) := by
  unfold sound Stage.table
  erw [AF.seq_bipIso,Form.reframe_trans]
  erw [← Form.reframe_tensorBip,← t.quiet_pair,Form.tensor_reframe_right]
  rfl

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
