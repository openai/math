module

public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-! # Transporting coherent ribbons across passages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon

@[implicit_reducible]
def liftSub {C : Ac} [Tensor C] (r : Ribbon C) (P : FullSub C)
    [P.MulClosed] [P.UnitClosed] (h : ∀ e, P.mem (r.obj e)) : Ribbon P.cat where
  obj e := ⟨_,h e⟩
  mul e f := P.liftIso (r.mul e f)
  unit := P.liftIso r.unit
  change e f := r.change e f
  change_self e := r.change_self e
  change_ne h := r.change_ne h
  assoc e f g := r.assoc e f g
  braid e f := r.braid e f
  lunit e := r.lunit e
  runit e := r.runit e

@[implicit_reducible]
def piRibbon {I : Type*} {C : I → Ac} [∀ i, Tensor (C i)]
    (r : ∀ i, Ribbon (C i)) : Ribbon (Ac.pi C) where
  obj e := Ac.piObj fun i => (r i).obj e
  mul e f := Ac.piIso fun i => (r i).mul e f
  unit := Ac.piIso fun i => (r i).unit
  change e f := Ac.piMor fun i => (r i).change e f
  change_self e := Mor.pi_ext fun i => (r i).change_self e
  change_ne h := Mor.pi_ext fun i => (r i).change_ne h
  assoc e f g := Mor.pi_ext fun i => (r i).assoc e f g
  braid e f := Mor.pi_ext fun i => (r i).braid e f
  lunit e := Mor.pi_ext fun i => (r i).lunit e
  runit e := Mor.pi_ext fun i => (r i).runit e

end OAI.NumberTheory.Langlands.Ribbon

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    (p : Passage U R S) {r : ∀ i, Ribbon (R i).B}

theorem ribbonUI (h : ∀ i, (r i).Valid) (e : ℝ) : UI U (fun i => (r i).bun e) :=
  UI.of_neutral ⟨Real.exp (-e), .of_forall fun i => ((h i).rank e).le⟩
    (.of_forall fun i => (h i).neutral e)

/-- The limiting coherent ribbon, given by applying the limit tensor functor. -/
@[implicit_reducible]
def ribbon (h : ∀ i, (r i).Valid) : Ribbon S.B :=
  ((Ribbon.piRibbon r).liftSub p.closed.sub (ribbonUI h)).push p.bundleT

def ribbonBridge (h : ∀ i, (r i).Valid) (e : ℝ) :
    Bridge p (fun i => (r i).bun e) ((p.ribbon h).bun e) :=
  p.bridge (ribbonUI h e)

theorem ribbon_valid (h : ∀ i, (r i).Valid) : (p.ribbon h).Valid where
  neutral e := (p.ribbonBridge h e).neutral (.of_forall fun i => (h i).neutral e)
  rank e := tendsto_nhds_unique (p.ribbonBridge h e).tendsto_rank
    (tendsto_const_nhds.congr' (.of_forall fun i => ((h i).rank e).symm))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage
