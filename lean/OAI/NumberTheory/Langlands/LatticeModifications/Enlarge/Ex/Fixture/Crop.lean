module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Credential
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.NormalTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Proving Ex credentials

Paid resolution: as `Bonus.Port.oldTrim_resolves`, but keeping all yaw labels.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

namespace Fixture

private theorem paid_resolution (e : Fixture K T) (t : e.u.H.Patch e.q)
    (g : e.bill.grove.Green (e.paid.gen e.c)) :
    (e.paid.gen e.c).Resolves e.paidIncl := by
  have v := g.solvent
  have b : e.u.H.Plotter e.q e.u.H.guard (e.u.oldTrimMap e.q) :=
    ⟨v.toBasic,v.guard,⟨.of_forall fun _ _ _ _ _ => id⟩,
      Subtype.property,fun i h => ⟨⟨i,h⟩,rfl⟩,fun a _ => ⟨a,.refl _ _⟩⟩
  exact (v.shelters t b).refuge.resolves

theorem credential_of_green [BookLaw] [Price.InitialAPI] [DayLaw] [CanvasLaw] [CastLaw]
    [EdenLaw] [XP.Service] (e : Fixture K T) {p s d}
    (h : e.Funds p s d) (t : e.u.H.Patch e.q)
    (g : e.bill.grove.Green (e.paid.gen e.c)) :
    e.Credential := by
  have v := h.backed.valid e.c e.c
  have x := h.age.prod.valid
  have y := h.backed.life.polished.toProduction.valid
  have z := h.age.green e.c
  have r := (e.u.join_witness z.basic.coherent x e.c).trans
    (e.u.oldTrim_resolves e.c e.q z t)
  have r' := paid_resolution e t g
  have den := Scene.dense _ x.ready (x.tiny _) r
  have den' := Scene.dense _ y.ready (y.tiny _) r'
  exact {
    valid := v
    bareResolution := r
    paidResolution := r'
    bare := den
    paidSetup := h.backed.life.polished.toStocked.toSetup
    paid_cast := h.backed.life.polished.toStocked.cast
    paidReady := y.ready
    paidWorks := y.works
    paidTiny := y.tiny _
    paid := den'
    offer b c high := offer y.works b c high _ den'
    domestic k := (payment_of_credit k).pre e.bareIncl
    accepts m x Q y _ _ _ r u receives h :=
      let ⟨s,j,jshows,ji⟩ := receives
      have k := credit v den r u
        ⟨s,j,jshows,⟨Graph.Rep.isoPre ji.some e.yawZero⟩⟩ h
      { credit := k
        maker R z rm eq := ⟨_,R,z,_,_,rm,eq ▸ k,rfl⟩
        unique := credit_unique v k }
  }

theorem linked_of_funds [DayLaw] [CanvasLaw] [CastLaw]
    (e : Fixture K T) {p s d} (h : e.Funds p s d) :
    e.Linked := by
  have x := h.age.prod.valid
  have fam : e.u.Family e.c := ⟨x.ready,x.tiny _,⟨_,e.u.F.cone.base_mem⟩⟩
  intro b a z
  apply congrArg (Graph.Rep.mk e.X.obj)
  funext i j f
  exact fam.old z a f _ (e.lift_shoot a f)

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
