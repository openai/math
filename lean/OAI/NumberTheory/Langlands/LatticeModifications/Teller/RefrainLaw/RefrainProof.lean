module

public import OAI.NumberTheory.Langlands.LatticeModifications.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Wheel
import OAI.NumberTheory.Langlands.LatticeModifications.Spoor

/-!
# Reprise law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open Lab _root_.CategoryTheory DG Supply PIT Emission Wall _root_.Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem RefrainLaw.build [Price.InitialAPI] [BookLaw] [SealLaw]
    [DayLaw] [DepositLaw] [AngleLaw] [BerthLaw]
    [SwitchgearAPI] [Forge.DialLaw] : RefrainLaw := by
  constructor
  intro _ I J K _ T x U V F r m p R S P D E b g n l k h
  let := Fintype.ofFinite P.footing.Ray
  obtain ⟨f,w,s,t⟩ := prism l k h
  have z := opticWheel_valid l s
  have a := opticWheel_valid k t
  rw [refract_optic] at a
  let map := (reprise x m r F).seeds P.ledger.heading.eff
  have y : ((opticWheel w).retake r).Valid E.paint.bill P.footing.stencil 1 map :=
    ⟨a.toPlaced.pre map, a.calibrated⟩
  have v := spans_spokes (I := I) P l.healthy
  rw [at_spokes] at v
  exact reissued_of_link (w := 1) l k {
    σ := P.footing.Ray
    d := fun _ => F.light n
    s := P.footing.stencil
    t := P.footing.stencil
    route := fun _ => rfl
    covers := v.covers
    a := opticWheel w
    b := (opticWheel w).retake r
    x := 1
    y := 1
    src := z
    tgt := y
    high := z.high l.served.polished.toStocked v.enters
    faired := repriseFaired l k h _ (z.loaded l.served.polished.toSetup)
      (y.loaded k.served.polished.toSetup) }

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
