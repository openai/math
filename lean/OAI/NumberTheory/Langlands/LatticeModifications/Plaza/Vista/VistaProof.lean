module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista.VistaPrep
public import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.Shift.Days

/-!
# From thinner to thicker via Bias and Halcyon
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

namespace Vista

open ArithmeticIntersections Arith Supply Solo DG Wall Filigree

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}
  [HaveLocale] [W.Installed] [Payroll W]
  {cn : Census} {r : Reservoir} {D : Daylight S}

theorem prove (p : Prize W r cn D) (b : Bias W cn) (q : Proxy W cn)
    (l : Halcyon.Shift) :
    Vista W r D where
  oriented h c _ _ s t := (earns p b h c s t).1
  identity h c _ s := (earns p b h c s (.self _ _)).2
  visa vase _ _ _ _ h _ up _ _ s t := by
    obtain ⟨i, j⟩ := pair_age vase h s t
    exact ⟨(earns p b h.toSite _ s t).1.admits, l.iso i j t.sub t.slots up
      (earns p b h.toSite _ s t).1.admits⟩
  thrift vase _ _ _ _ h _ up _ _ s t _ _ u := by
    obtain ⟨i, j⟩ := pair_age vase h s t
    exact l.thrift i j t.sub t.slots up (earns p b h.toSite _ s t).1.admits u
  proxy h c _ _ s t := by
    obtain ⟨_, _, _, f⟩ := brief p h s
    exact ((q.cut f t).self c (h.fits (t.sub.trans (sub s)))).symm

end Vista
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
