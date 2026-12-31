module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu

/-!
# Unary appointments, jointly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticShtukas Dawnfold Legation Tender
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X W : WireSys B.N}
variable {I D : Type} {U : UFrame I}

namespace View

variable {v : View S X W} {r : Rower S X W} {rs : D → Rower S X W} {f : Face}
  {x : Col → S.clock.Color} {L : v.Panel f}
variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}

theorem Sees.sailing [Vesper] (h : v.Sees r f x L) :
    v.Sailing r f x :=
  Vesper.sailing h.toDrives h.clear

theorem Sees.hears (h : v.Sees r f x L) (U : UFrame I) :
    Cafe.Hears (r.camp x h.ready I) U v.ban v.style.maple (fun _ => L) :=
  let ⟨d, e⟩ := h.plays
  ⟨d, Eventually.of_forall fun _ => e⟩

theorem Sees.pitch [Vesper] (h : v.Sees r f x L) (U : UFrame I)
    (welcome : good r.o r.l) :
    Cafe.Pitch good (r.camp x h.ready I) U f v.ban v.style.maple (fun _ => L) :=
  ⟨h.sailing.polar U, h.hears U, le_rfl, welcome, Vesper.shares _ _ _ _ U⟩

theorem Sailing.win (h : v.Sailing r f x) {A : Badges} {z}
    (hz : Rate U f A z)
    {m : Bid S (fun _ : I => W) (lot A z)}
    (hm : Pass (hike (r.pool v.style x I).far) U A z m) :
    (r.row v.style x).Wins U A z (fun i => v.tie.sp (m i)) := by
  apply Row.wins_iff.mpr
  exact Pontoon.pullback (Eventually.of_forall h.floats)
    (Eventually.of_forall h.docked) (h.raises_zero U)
    ((h.lag 0).legal.climate (Eventually.of_forall fun _ => rfl))
    (h.polar U).climate hz hm

theorem Morning.hydra [Vesper] (h : v.Morning rs f x)
    (guide : Cafe.Guide S B good) (welcome : ∀ d, good (rs d).o (rs d).l) :
    Hydra (fun d => (rs d).row v.style x) f := by
  obtain ⟨L, e⟩ := h
  intro I U A z hz
  have pitch d := (e d).pitch (good := good) U (welcome d)
  cases isEmpty_or_nonempty D
  · exact ⟨fun _ => ⊥, isEmptyElim⟩
  · let c : D := Classical.ofNonempty
    obtain ⟨m, hm⟩ := guide.fills (pitch c) A z hz
    refine ⟨fun i => v.tie.sp (m i), fun d => (e d).sailing.win hz ?_⟩
    exact guide.transfers (pitch c) (pitch d) (Vesper.shares _ _ _ _ U)
      (Vesper.shares _ _ _ _ U) A z hz m hm

end View

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
