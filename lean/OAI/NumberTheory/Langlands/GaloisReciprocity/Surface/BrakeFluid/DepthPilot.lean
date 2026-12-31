module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.DepthAdd
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.LayerStair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PairInd

/-!
# Depth activation at the base scale
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

open Tiles _root_.MeasureTheory

variable {K : Sky} {S : Static} {F : Surface K S}
variable {L : Shape K} {p : Pixel L} {A B C : Alphabet}

/-- Combined depth activation hypotheses. -/
structure Laws (F : Surface K S) : Prop where
  energy : K.BasicEnergy
  slots : F.SlotLaw
  response : F.ResponseLaw
  depth : F.DepthAdd

/-- Regular pixelization. -/
structure Good (p : Pixel L) : Prop where
  active : L.Active
  panes : ∀ i, (p.shape i).Regular

def pilot (F : Surface K S) (p : Pixel L) (A) (x : p.pane → S.Flag A) : F.board.Flag A :=
  F.resp (F.deep p x)

namespace Laws

open MeasureTheory.Langlands

variable (h : Laws F) (g : Good p)
include h

theorem start (a : L.Active) : F.resp (⊤ : (F.slot L).Cut A) = .constant 1 := by
  refine eq_of_le_of_rk_ge (h.response.range_resp a _).2 ?_
  simp [Score2.rk_eq, h.response.mean_resp a, h.slots.board_rank, (h.slots.slot_rank L).mpr a.pos]

theorem stop (a : L.Active) : F.resp (⊥ : (F.slot L).Cut A) = .constant 0 := by
  symm
  refine eq_of_le_of_rk_ge (h.response.range_resp a _).1 ?_
  simp [Score2.rk_eq,h.response.mean_resp a]

theorem scalar (a : L.Active) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    F.resp (F.early L t (A:=A)) = .constant t := by
  rcases ht.1.eq_or_lt with e|e
  · rw [← e, h.slots.early_bot L le_rfl, h.stop a]
  have m : (L.head t).mass = t * L.mass := by
    rw [Shape.mass_head,min_eq_left ht.2,max_eq_left ht.1]
  have b : (L.head t).Active :=
    ⟨Stair.regular_head h.energy a.reg _, m.symm ▸ mul_pos e a.pos⟩
  rw [early, h.response.resp_into b a _ rfl, h.start b, m, mul_div_cancel_right₀ _ a.pos.ne']
  apply Score2.toScore_injective
  ext s
  simp [Score.ge_scale _ e, div_le_iff₀ e]

omit h in
private lemma mean_est {T : Type} [CompleteLattice T] [Ranked T] [CutOK T]
    (z : Score2 T) (hz : z.InRange 0 1) :
    z.pair z ≤ z.mean := by
  rw [Score.pair_self_eq_integral]
  refine integral_mono_ae z.l2 z.l2.l1 ((Score.ae_mem_iff.mpr hz).mono ?_)
  rintro t ⟨ha,hb⟩
  simpa [sq] using mul_le_of_le_one_right ha hb

theorem static (a : L.Active) (x : S.Cut A) :
    F.resp ((F.slot L).st x) = F.board.play (.ind x) := by
  let z := F.resp ((F.slot L).st x)
  let y := F.board.play (.ind x)
  have r := (h.slots.slot_rank L).mpr a.pos
  have up : rk x ≤ z.pair y := by
    have test := h.response.support a ((F.slot L).st x) (F.board.play (.ind x))
      (F.board.play_bounded (Score.bounded_ind _))
    rw [Fee.pay_play, Beam.flag_play] at test
    simpa [z,y,h.slots.cost_total,r] using test
  have zn : z.pair z ≤ rk x :=
    (mean_est _ (h.response.range_resp a _)).trans_eq (by
      simp [h.response.mean_resp a,r])
  have yn : y.pair y = rk x := by simp [y,h.slots.board_rank]
  have lim : dist z y ^ 2 ≤ 0 := by
    rw [Score2.dist_eq, Score.d2_sq z.l2 y.l2]
    linarith
  exact dist_eq_zero.mp (by nlinarith)

theorem deep_const (p : Pixel L) (x : S.Flag A) : F.deep p (fun _ => x) = F.layer L x := by
  rw [deep,p.paint_const h.slots]; rfl

include g

theorem cst {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    pilot F p A (fun _ => .constant t) = .constant t := by
  rw [pilot,h.deep_const,h.slots.layer_constant,h.scalar g.active ht]

theorem binary : Binary F p (pilot F p) := by
  constructor
  · intro A x y e
    refine h.response.resp_mono g.active ((p.split h.slots).le_iff.mpr fun i => ?_)
    rw [h.slots.proj_deep,h.slots.proj_deep]
    exact h.slots.layer_mono _ (e i)
  · intro A x hx
    simp only [pilot,Score2.rk_eq,h.response.mean_resp g.active,p.mean_paint h.slots]
    rw [(p.split h.slots).rk_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [h.slots.proj_deep,h.slots.rk_layer _ _ (hx i), ← mul_assoc,p.wt_mul_rank h.slots]

theorem diag (x : S.Flag A) (hx : x.InRange 0 1) :
    pilot F p A (fun _ => x) = F.board.play x :=
  (h.binary g).diag h.slots g.active.pos (fun _ => h.cst g)
    (fun z => by rw [pilot,h.deep_const,h.slots.layer_ind,h.static g.active]) x hx

theorem run (q : Port A B) (x : p.pane → S.Flag A) :
    pilot F p B (fun i => S.run q (x i)) = F.board.run q (pilot F p A x) := by
  unfold pilot
  rw [← h.response.resp_push g.active]
  congr 1
  refine (p.split h.slots).inj (fun i => ?_)
  rw [h.slots.proj_deep,Beam.cut_push,h.slots.proj_deep,h.slots.push_layer]

theorem add {q : Port A C} {r : Port B C} (ha : q.Apart r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1)
    (x : p.pane → S.Flag A) (y : p.pane → S.Flag B)
    (hx : ∀ i, (x i).InRange 0 s) (hy : ∀ i, (y i).InRange 0 t) :
    pilot F p C (fun i => S.run q (x i) + S.run r (y i)) =
      F.board.run q (pilot F p A x) + F.board.run r (pilot F p B y) :=
  (h.binary g).add h.slots g.active.pos q r hs ht hst
    (h.depth g.active p g.panes ha hs ht hst) x y hx hy

theorem shift {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1)
    (x : p.pane → S.Flag A) (hx : ∀ i, (x i).InRange 0 s) :
    pilot F p A (fun i => (x i).addConst t) = (pilot F p A x).addConst t := by
  have e := h.add g (Port.apart A A) hs ht hst x (fun _ => .constant t) hx
    (fun _ => ⟨Score.constant_mono ht, le_rfl⟩)
  rw [h.cst g ⟨ht,by linarith⟩] at e
  apply (F.board.isometry_run (.left A A)).injective
  rw [← h.run g]
  simpa [translate] using e

omit g in
private lemma bill {X : Shape K} (m : X.Starts L) (s : X.side = L.side)
    (x : X.Regular) (a : L.Regular) (d : S.Flag A) :
    (F.fee L).bill (F.into m (F.layer X d)) ≤ ↑(X.energy + X.mass * L.otherMass : ℝ) := by
  rw [h.slots.bill_into m s x a, h.slots.layer_eq_stair]
  refine (add_le_add (h.slots.bill_stair h.energy x d)
    (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_right (m.spread_nonneg s)
      ((F.slot _).rk_le_one _)))).trans_eq ?_
  rw [← EReal.coe_add,Shape.spread]
  congr 1; ring

theorem budget (x : p.pane → S.Flag A) :
    F.fuel (F.deep p x) ≤
      ↑((∑ i, (p.shape i).energy) + 2 * L.mass * L.otherMass : ℝ) := by
  rw [fuel,mul_assoc,two_mul, ← add_assoc,EReal.coe_add]
  refine add_le_add ?_ le_rfl
  refine (h.slots.bill_le_sum_into p.partition _).trans ?_
  rw [p.partition.mass_eq,Finset.sum_mul, ← Finset.sum_add_distrib, ereal_coe_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  change (F.fee L).bill (F.into _ ((p.proj F i).cut _)) ≤ _
  rw [h.slots.proj_deep]
  exact h.bill _ (p.partition.side i) (g.panes i) g.active.reg _

end Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid
