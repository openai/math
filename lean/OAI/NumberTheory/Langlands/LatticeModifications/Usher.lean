module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cafe.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Torque
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Camp.Grove
import OAI.NumberTheory.Langlands.LatticeModifications.Showcase
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.FitProof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.Fr.API.Full

/-!
# Era closures
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]

theorem Cafe.stageGuide (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (inc : ∀ o l, good o l → o.Income l)
    (torq : ∀ o l, good o l → o.Torque l) :
    Cafe.Guide S B good := by
  apply Camp.cafeGuide good inc
  intro I J X p U f g h A z rate P ambit a reads
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp rate.single
  have jm : j ∈ f.slots := rate.toOn.slots (by simp [e])
  exact torq _ _ g p.ready (h.climate.mono rate.face)
    ⟨le_rfl,rate.flight⟩ e (h.halo _ jm)
    (h.sharp.mono fun _ hi k hk => hi k (rate.toOn.slots hk)) ambit reads

theorem Cafe.stagePlayhouse (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (h : ∀ o l, good o l → o.choir.Valid) :
    Cafe.Playhouse S B good := by
  have := haveLocale
  have := haveTrajectory
  have := Tori.fit
  have := ShellProof.shellAPI
  have : ∀ p : Nat.Primes, Fr.DegreeAPI p := by
    intro p
    have := Fr.API.proved p
    infer_instance
  have := Rates.Close.agencyAPI
  exact cafePlayhouse good fun o l g => ⟨l.detection, h o l g⟩

theorem Camp.stageGuide (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (inc : ∀ o l, good o l → o.Income l)
    (torq : ∀ o l, good o l → o.Torque l) :
    Camp.Guide S B good := by
  exact (Cafe.stageGuide good inc torq).plainGuide

theorem stagePlayhouse (good : ∀ o : Outpost B, S.Scope o.p → Prop)
    (h : ∀ o l, good o l → o.choir.Valid) :
    Playhouse S B good := by
  exact (Cafe.stagePlayhouse good h).plainPlayhouse

end OAI.NumberTheory.Langlands.LatticeModifications
