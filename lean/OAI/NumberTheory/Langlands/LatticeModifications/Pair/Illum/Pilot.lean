module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Headline

/-! # Viewer billboards -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


open Calibration
variable {g : Focus O} {e : Spool f U}

lemma canShoot [ScreenLaw] (g : Focus O)
    [O.fol.U.CI] {d} (v : O.fol.bill.Production O.L d)
    (o : O.fol.Open) (sharp : g.Sharp)
    (e : Spool f U) : Nonempty (Camera e g) := by
  have h : ∃ p a, (sign e g).Billboard p a :=
    Folio.Headline.billboard (F := O.fol) (L := O.L) (m := O.c) (d := fun _ => f.scale) (l := f.binding I) (n := g.l) e.step e.z g.ready v o sharp
  obtain ⟨p,a,r⟩ := h
  obtain ⟨b,h,j⟩ := r.plays
  exact ⟨⟨a,b,h,j,p,r⟩⟩

lemma Camera.revel (k : Camera e g) :
    O.venue.Revel (len _) k.showpiece := k.billboard.choose_spec.revel

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable {j : TFun N f.H} (h : Greeting j)



omit [Db.Law] in
lemma Greeting.width (h : Greeting j) (U : UFrame I) (x) :
    Langlands.len (f.A U) ((j.seq (U.rankedDiagT _)) x) = Langlands.len N x :=
  ((U.rankedDiag_scales f.H).len_eq (j x)).trans (h.len x)

include h

lemma Camera.scale (k : Camera e g) {z} (hz : z ∈ O.L.tube) (a : N) :
    (O.venue.P.price z).Factor (O.venue.P.price z) (fun x => k.invite j x a) (len N a) :=
  h.width U a ▸ k.revel.factor _ hz

lemma Camera.regular (k : Camera e g) : Regular (k.invite j) :=
  k.revel.regular.smaller _ (h.width U)


omit h

class InvitationLaw : Prop where
  valid {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N] :
    Law.JoinPrinciple N → PanelLitAPI N ∧ LocalAPI N

lemma excited [InvitationLaw] [Law.Calc] [Law.PortCriterion] [CanvasLaw] [CastLaw]
    [O.fol.U.CI] {d} (v : O.fol.bill.Production O.L d) : Lively g := by
  intro N _ _ _ _ _ j r e k
  obtain ⟨_,_⟩ := InvitationLaw.valid r.join
  obtain ⟨p,h⟩ := k.billboard
  refine ⟨k.regular r,fun z hz => ?_⟩
  exact Folio.Headline.lit (l := f.binding I) (d := fun _ => f.scale)
    (R := e.step) (z := e.z) (m := O.c) (n := g.l) (f := g.ready)
    v h j r.len (fun _ => r.rote) hz

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
