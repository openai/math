module

public import OAI.NumberTheory.Langlands.Law.Observation
public import OAI.NumberTheory.Langlands.Law.TwoWays

/-! # External rails -/

noncomputable section

@[expose] public section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C D A B : Ac.{0}}

namespace Rail

def JointIso.ofBox {r s : Rail (bx C A) D}
    (l : AI r.left s.left) (k : AI r.right s.right)
    (h : ∀ x a, r.wire.app (packet x a) ≫ₐ (k.app _).hom =
      (l.app _).hom ≫ₐ s.wire.app (packet x a)) :
    JointIso r s :=
  ⟨l,k,BoxAc.at_on (r.wire.seq k.hom) (l.hom.seq s.wire) h⟩

variable (r : Rail C D) (K : BiAF D A B)

abbrev spread : Rail (bx C A) B where
  left := BoxAc.lift (K.pre r.left (.id A))
  right := BoxAc.lift (K.pre r.right (.id A))
  wire := BoxAc.extend (K.preAT r.wire (.id _))

abbrev boxed (r : Rail C D) (A : Ac.{0}) :=
  r.spread (BoxAc.box D A)

def spread_box :
    JointIso ((r.boxed A).post (BoxAc.lift K)) (r.spread K) :=
  .ofBox (BoxAc.extendIso (.refl _)) (BoxAc.extendIso (.refl _)) fun _ _ =>
    (Mor.seq_aid _).trans (Mor.aid_seq _).symm

variable [Tensor A] [Tensor B]

/-- Paired evaluation with coefficients via j. -/
abbrev out (r : Rail C B) (j : TFun A B) :=
  r.spread ((ActionA.regular B).restrict j).toBiAF

def out_box (F : AF D B) (j : TFun A B) :
    JointIso ((r.boxed A).post (outdoors F j)) ((r.post F).out j) :=
  spread_box r (((ActionA.regular B).restrict j).pre F (.id A))

abbrev atHome (r : Rail C A) := r.out (.id A)

def rollSpread (S : ActionA D A) (a : A) :
    JointIso ((r.spread S).post (S.right a))
      ((r.spread S).pre ((BoxAc.action C A).right a)) :=
  .ofBox (BoxAc.evalAt S r.left a) (BoxAc.evalAt S r.right a) fun x b => by
    have h := S.assoc_nat (r.wire.app x) (aid b) (aid a)
    rw [tMap_aid] at h
    exact h

variable [Abel B] [Measured B] [TensorMeasured B]

theorem out_pay (r : Rail C B) (j : TFun A B) (o : PPObs (bx C A)) (a : A) :
    (o.map ((BoxAc.action C A).right a)).pay (r.out j) = o.pay (r.out j) * len B (j a) := by
  let S := (ActionA.regular B).restrict j
  rw [← o.pay_pre,← o.pay_iso (rollSpread r S a),mul_comm]
  apply o.pay_post
  refine (AF.scales_iff_rk ((len B).nonneg _)).mpr ?_
  intro x y f
  change (len B).rk (f ⊗ₐ j.map (aid a)) = _
  rw [j.map_aid]
  exact (tRight_scales (j a)).rk_mul f

end Rail
end OAI.NumberTheory.Langlands.Law

/-! ## Old-coefficient simultaneous optimum -/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

namespace Optim

variable {C D A B : Ac.{0}}

/-- Universal edge. -/
abbrev path (C : Ac.{0}) : Rail C (Edge C) :=
  ⟨Gate.L (.id C),Gate.R (.id C),Collage.join (.id C) (.id C)⟩

/-- Rail of an edge diagram. -/
abbrev run (Z : AF (Edge C) D) := (path C).post Z

variable [Tensor A] [Tensor B] [Abel A] [Measured A] [Abel B] [Measured B]

abbrev project (Z : AF C B) (j : TFun A B) := observe Z j.toAF

variable (M N : AF C A)

/-- Prescribed sides as projected laws. -/
structure Contest (Z : AF (Edge C) B) (j : TFun A B) : Prop where
  scales : j.toAF.Scales 1
  left : project (run Z).left j = own M
  right : project (run Z).right j = own N

/-- Simultaneous optimum (as seen from A). -/
structure Master (Z : AF (Edge C) B) (j : TFun A B) : Prop
    extends Contest M N Z j where
  covers : PPObs.Covers (BoxAc.action C A) (spin M) (spin N) ((run Z).out j)

variable [TensorMeasured A] [Serre.Available.{0}]

abbrev descProj {I : Type} {U : UFrame I} (Z : AF C (Step U A)) :=
  project Z (U.rankedDiagT A)

/-- Descended master row. -/
structure Crown {I : Type} {U : UFrame I} (Z : AF (Edge C) (Step U A)) : Prop where
  master : Master M N Z (U.rankedDiagT A)
  desc : Descends (descProj Z) Z

class ClassicAPI : Prop where
  optimize {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] [QLinear A]
    (hs : HasSeed A) (M N : AF C A) :
    ∃ (I : Type) (U : UFrame I) (W : Step U A)
      (t : AT (M.seq (via U W)) (N.seq (via U W))),
      len _ W = 1 ∧ Crown M N (track t)

end Optim
end OAI.NumberTheory.Langlands.Law

/-! ## Master calculus -/

namespace OAI.NumberTheory.Langlands.Law.Optim

open scoped Ac

variable {C A B K : Ac.{0}}
variable [Tensor B] [Tensor K] [Abel B] [Measured B] [Abel K] [Measured K]
variable [Tensor A] {j : TFun A B} {k : TFun A K}

theorem same_outdoors {F : AF C B} {G : AF C K} (h : project F j = project G k) :
    RanksSame (outdoors F j) (outdoors G k) :=
  (BoxAc.observe_eq_iff ..).mp h

theorem project_pull {D : Ac.{0}} {F : AF C B} {G : AF C K}
    (h : project F j = project G k) (v : AF D C) :
    project (v.seq F) j = project (v.seq G) k :=
  congrArg (fun L => TLaw.pull L v) h

variable {Z : AF (Edge C) B} {Y : AF (Edge C) K}

theorem same_pay (h : project Z j = project Y k) (o : PPObs (bx C A)) :
    o.pay ((run Z).out j) = o.pay ((run Y).out k) := by
  rw [run,run,← o.pay_iso ((path C).out_box Z j),← o.pay_iso ((path C).out_box Y k)]
  exact o.pay_same _ (same_outdoors h)

variable [Abel A] [Measured A] {M N : AF C A}

theorem Contest.same_left (h : Contest M N Z j) :
    RanksSame (spin M) ((run Z).out j).left :=
  same_outdoors (j := .id A) h.left.symm

theorem Contest.same_right (h : Contest M N Z j) :
    RanksSame (spin N) ((run Z).out j).right :=
  same_outdoors (j := .id A) h.right.symm

theorem Master.transfer (h : Master M N Z j)
    (u : k.toAF.Scales 1) (e : project Y k = project Z j) :
    Master M N Y k where
  scales := u
  left := (project_pull e (path C).left).trans h.left
  right := (project_pull e (path C).right).trans h.right
  covers o _ v := (h.covers o v).trans (same_pay e o).ge

variable [TensorMeasured B]

theorem Contest.low (h : Contest M N Z j) (o : PPObs (bx C A)) :
    o.Low (BoxAc.action C A) (spin M) (spin N) (o.pay ((run Z).out j)) := by
  refine o.low_pay _ _ _ _ h.same_left h.same_right ?_
  intro a
  rw [Rail.out_pay,h.scales.len_eq]

theorem Master.optimal (h : Master M N Z j) :
    PPObs.Optimal (BoxAc.action C A) (spin M) (spin N) ((run Z).out j) :=
  fun o _ => ⟨(h.low o).mono, h.covers o⟩

theorem Master.pay_max (h : Master M N Y k) (g : Contest M N Z j)
    (o : PPObs (bx C A)) :
    o.pay ((run Z).out j) ≤ o.pay ((run Y).out k) :=
  h.covers o (g.low o)

variable [TensorMeasured A] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J} {Z : AF (Edge C) (Step U A)}

theorem Crown.transfer (h : Crown M N Z) {Y : AF (Edge C) (Step V A)}
    (e : Descends (descProj Z) Y) :
    Crown M N Y := by
  have k : descProj Y = descProj Z := e.observe
  rw [← k] at e
  exact ⟨h.master.transfer (V.rankedDiag_scales A) k,e⟩

theorem Crown.reindex (h : Crown M N Z) (r : V.Reindex U) :
    Crown M N (Z.seq (r.ranked _)) :=
  h.transfer (Descends.reindex h.desc r)

theorem Crown.descends_left (h : Crown M N Z) :
    Descends (own M) (run Z).left := by
  rw [← h.master.left]
  exact Descends.pull h.desc (path C).left

theorem Crown.descends_right (h : Crown M N Z) :
    Descends (own N) (run Z).right := by
  rw [← h.master.right]
  exact Descends.pull h.desc (path C).right

end OAI.NumberTheory.Langlands.Law.Optim
