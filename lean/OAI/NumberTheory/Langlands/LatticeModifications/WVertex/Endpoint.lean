module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Paid
import OAI.NumberTheory.Langlands.LatticeModifications.WVertex.Vote
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.WBid.Toss
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Sticker

/-!
# Endpoint specialization of vanishing cuts

At the ordinary word endpoint used to interpret a kernel,
the vanishing cut specializes to the unary opal via that very presentation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open ArithmeticIntersections Arith Supply Solo Stay Stamp Issued Plaza DG Pair.Illum Exchange.Borealis
open _root_.Filter
open scoped Ac _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
    {W : Palace S} {I : Type} {U : UFrame I}
    {H : Plaza.Station W U} {b : Bool} {q : H.Pulse} {z : ℚ}
    {D : Daylight S} {r : Wall.Reservoir} {C : Worth.Patch S} {c : Seal.Mode}
    {wide : PIT.Qty → Prop} {e : H.spool}
    (Y : Bare e (face H b) H.recd c wide)
    (g : Oriel.Assay (lights H q) U (face H b) H.a H.recd z)
    (w : Pearl H.star U H.recd (face H b))

variable (q z) in
abbrev prescription : DomainLog H.P H.recd w.toBuoy :=
  fun i => H.P.turn (q.o z (Stamp.word H.P H.recd w.toBuoy i.1))

structure Endpoint (V : Sb w.slate.full) (p : DomainLog H.P H.recd w.toBuoy) : Prop where
  exists_rep : ∃ a, (plan H.P U).sub w.slate.full a = V
  specializes (a : ∀ i, Sb (wire (P := H.P) w i)) (ha : (plan H.P U).sub w.slate.full a = V) :
    Like U
      (fun i => negative H.P (issueOne (P := H.P) w i) (a i))
      (develop H.P H.recd w.toBuoy p)
  cost :
    Tendsto (wordCost H.t p) U.f (𝓝 (len _ V.quot / (1 / H.P.vol)))

structure Deployed : Prop extends Profile g Y where
  endpoint (w : Pearl H.star U H.recd (face H b)) (l : XP.Live (face H b) H.a w.fare z) :
    Endpoint w (token g w.slate) (prescription q z w)

theorem deploy [VelocityKit.{0}]
    (p : Paid H b q) (rdy : H.KReady D r C c) : Deployed Y g := by
  have prof : Profile g Y := by
    cases b
    · exact profile g Y p.table rdy.inert rdy.spun.l
    · exact profile g Y p.table rdy.inert rdy.spun.r
  refine ⟨prof, ?_⟩
  intro w l
  have rep := (plan H.P U).sub_surjective w.slate.full (token g w.slate)
  let spec (a : ∀ i, Sb (wire (P := H.P) w i)) (ha : (plan H.P U).sub w.slate.full a =
      token g w.slate) :=
    (Issued.shares_iff (P := H.P) w a
      (WBid.toss (P := H.P) w q.o H.a z)
      (by
        rw [ha]
        have c := prof.atPearl w l
        rw [token_vote H w g l] at c
        exact c)
      (prescription q z w)).mp (WBid.shares_toss w p.wallet l)
  refine ⟨rep, spec, ?_⟩
  obtain ⟨a, ha⟩ := rep
  rw [← ha]
  let := rdy.printed
  let := rdy.sprint
  refine unary_colength w (rdy.qualified.epic w) ?_ (one_div_pos.mpr H.p.vol_pos)
    (prescription q z w) a (spec a ha)
  cases b
  · exact rdy.qualified.price_left w
  · exact rdy.qualified.price_right w

omit [Db.Law] in
theorem raw_zero (p : Paid H b q) (l : XP.Live (face H b) H.a w.fare 0) :
    ∀ᶠ i in U.f, q.o 0 (Stamp.word H.P H.recd w.toBuoy i) = ⊥ := by
  refine (p.wallet.gem w.valid.focal.toOrdMark l).mono fun i hi => ?_
  exact hi.symm.trans (q.o.gem_zero _)

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
