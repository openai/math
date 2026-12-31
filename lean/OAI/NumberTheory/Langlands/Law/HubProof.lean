module

public import OAI.NumberTheory.Langlands.Law.Hub
public import OAI.NumberTheory.Langlands.Law.JoinReduction
import OAI.NumberTheory.Langlands.Law.TwoWays

/-! # Observation as pivot -/

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C A B : Ac.{0}} [Abel A] [Abel B]

theorem Binder.sub_cut {x : C} (V : Binder x) (F : AF C A) {j : AF A B} (hj : j.Exact) :
    j.sub (V.cut F) = V.cut (F.seq j) := by
  rw [cut,hj.sub_pull,hj.sub_range]
  rfl

variable [Measured A]

theorem gap_ker {x y : A} (S : Sb x) (f : Mor x y) :
    gap S f.ker = (len A).sb (f.push S) := by
  rw [gap,Sb.rk_eq,Sb.rk_eq,sub_eq_iff_eq_add]
  exact ((len A).sb_push_add f S).symm

theorem gap_range {x y : A} (f : Mor x y) (T : Sb y) :
    gap f.range T = len A (f.pull T).quot := by
  rw [Sb.gap_eq_rk,Length.rk_incl_seq,← Mor.range_seq]
  change (len A).rk (f ≫ₐ T.proj) = _
  rw [Length.rk_eq_quot_ker,Mor.ker_seq,Sb.ker_proj]

namespace PPObs

variable (o : PPObs C) (F G : AF C A)

@[instance_reducible]
def block : Pivot F G :=
  ⟨_,_,_, (o.num.cut F).incl, (o.den.cut G).proj⟩

omit [Measured A] in
theorem pay_pivot [Measured B] {j : AF A B} (hj : j.Exact)
    (t : AT (F.seq j) (G.seq j)) :
    o.pay (running t) = Pivot.points t ((o.block F G).map j) := by
  change gap ((t.app _).push (o.num.cut (F.seq j))) (o.den.cut (G.seq j)) = _
  rw [← Binder.sub_cut _ _ hj,← Binder.sub_cut _ _ hj,
    hj.sub_eq_ker_proj (o.den.cut G),gap_ker,← Mor.seq_push]
  change (len B).sb (Mor.push _ (j.map _).range) = _
  rw [← Mor.range_seq]
  rfl

variable [Tensor A] [TensorMeasured A]

theorem expense {a : A} (V : Binder (packet o.x a)) :
    (o.block F G).expense V =
      (o.map ((BoxAc.box C A).right a)).cost (spin F) (spin G) V := by
  rw [Pivot.expense,← gap_ker,← gap_range]
  change _ = gap (o.num.cut (F.seq (tRight a))) _ + gap _ (o.den.cut (G.seq (tRight a)))
  rw [← Binder.sub_cut _ _ (tRight_exact a),← Binder.sub_cut _ _ (tRight_exact a),
    (tRight_exact a).sub_eq_ker_proj (o.den.cut G)]
  rfl


theorem Low.pivot {o : PPObs C} {F G : AF C A} {S : ActionA C A} {d : ℝ}
    (h : o.Low S F G d) (l : RanksSame (spin F) (indoors S F))
    (r : RanksSame (spin G) (indoors S G)) :
    (o.block F G).Low d := by
  intro a V
  rw [expense,cost_same _ l r]
  exact h a (V.map (collapse S))

end PPObs
end OAI.NumberTheory.Langlands.Law

/-!
## Proof: average the internally optimal law

Because of the expense comparison the pivot gives all observations. The
lower bounds are rank floors under shift; thus as in joining we obtain a
compatible joint law (hence also a descended realization) retaining them.
-/

namespace OAI.NumberTheory.Langlands.Law.Hub

open scoped Ac
open ActionA PPObs

variable [Serre.Available.{0}]
variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {S : ActionA C A} (J : Hub S) (F G : AF C A)
  {I : Type} {U : UFrame I}

private theorem start [AllLengths A] [QLinear A] [Pivot.API] (hs : HasSeed A)
    (hg : J.Good) (p : IsBalanced S (own F)) (q : IsBalanced S (own G)) :
    ∃ (I : Type) (U : UFrame I) (Z : AF J.cat (Step U A)),
      Crossing J (own F) (own G) (observe Z (U.rankedDiag A)) ∧
      Covers S F G (J.rail.post Z) := by
  obtain ⟨_, ⟨_,V,W,t,w,rfl⟩,h⟩ := Pivot.API.attain hs F G
  obtain ⟨L⟩ := hg.extends_diagram (F.seq (via V W)) (G.seq (via V W)) t
  let i : Rail.JointIso (J.rail.post L.lift) (running t) :=
    ⟨L.left,L.right,L.edge⟩
  refine ⟨_,V,L.lift,⟨step_realizable _, ?_, ?_⟩, ?_⟩
  · exact (observe_iso L.left (.refl _)).trans (Descends.observe (Descends.amp (descends_diag V F) w))
  · exact (observe_iso L.right (.refl _)).trans (Descends.observe (Descends.amp (descends_diag V G) w))
  · intro o d k
    rw [o.pay_iso i,o.pay_pivot F G ((V.rankedDiag_scales A).exact.seq (tRight_exact W))]
    apply (h _ _).mpr
    exact k.pivot
      (RanksSame.symm ((balance_iff_box S F (.id A)).mp p))
      (RanksSame.symm ((balance_iff_box S G (.id A)).mp q))

private theorem side {M : AF C (Step U A)}
    (m : observe M (U.rankedDiag A) = own F) : RanksSame F M := by
  intro x y f
  rw [← own_rk,← m]
  exact observe_rk M (U.rankedDiagT A) _

omit [Serre.Available] in
private theorem roll_dues (p : IsBalanced S (own F)) (a : A)
    {x y : C} (f : Mor x y) :
    (len A).rk (((S.right a).seq F).map f) = (len A).rk (F.map f) * len A a := by
  have h : RanksSame (indoors S F) (spin F) := (balance_iff_box S F (.id A)).mp p
  refine (h ((BoxAc.box C A).map f (aid a))).trans ?_
  rw [mul_comm]
  exact (tRight_scales a).rk_mul (F.map f)


variable (p : IsBalanced S (own F)) (q : IsBalanced S (own G))
include p q

private theorem floor_board {Z : AF J.cat (Step U A)}
    (z : Crossing J (own F) (own G) (observe Z (U.rankedDiagT A).toAF))
    (pay : Covers S F G (J.rail.post Z))
    (o : PPObs C) (d : ℝ) (k : o.Low S F G d) :
    RankFloor J.action (observe Z (U.rankedDiagT A).toAF)
      (o.board J.rail) (o.dues F G + d) := by
  intro a _
  rw [observe_rk,add_mul]
  let Y := (J.action.right a).seq Z
  let i : Rail.JointIso (J.rail.post Y) ((J.rail.post Z).pre (S.right a)) :=
    (J.roll a).post Z
  change _ ≤ (len _).rk (Y.map _)
  rw [board_rk,o.pay_iso i,pay_pre]
  refine add_le_add (le_of_eq ?_) (pay _ (k.map a))
  have l : RanksSame ((S.right a).seq F) (J.rail.left.seq Y) :=
    ((side F (M := J.rail.left.seq Z) z.left).pre _).trans (.of_iso i.l.symm)
  have r : RanksSame ((S.right a).seq G) (J.rail.right.seq Y) :=
    ((side G (M := J.rail.right.seq Z) z.right).pre _).trans (.of_iso i.rgt.symm)
  rw [← o.dues_same l r,dues,dues,roll_dues F p a,roll_dues G q a,add_mul]


omit p q

public theorem prove [Pivot.API] [LadderAPI] [Calc] [Conic]
    (bal : ∀ {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      [QLinear A] [AllLengths A], HasSeed A → ShiftBalance A) :
    Hub.API := by
  constructor
  intro C A _ _ _ _ _ _ hs S J hg F G p q
  obtain ⟨_,_,_,z,m⟩ := start J F G hs hg p q
  obtain ⟨T,t,c,h⟩ := average_crossing (bal hs) hg
    ⟨realizable_own F,p⟩ ⟨realizable_own G,q⟩ z
  obtain ⟨_,V,Z,-,w⟩ := t.real.descends hs
  have e : observe Z (V.rankedDiagT A).toAF = T := w.observe
  subst T
  refine ⟨_,V,Z,_,w,c.balanced,t.left,t.right,?_⟩
  intro o d k
  have b := h _ _ (floor_board J F G p q z m o d k)
  have l := side F (M := J.rail.left.seq Z) t.left
  have r := side G (M := J.rail.right.seq Z) t.right
  rw [observe_rk,board_rk,o.dues_same l r] at b
  exact le_of_add_le_add_left b

end OAI.NumberTheory.Langlands.Law.Hub
