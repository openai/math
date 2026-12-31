module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Saturation
public import OAI.NumberTheory.Langlands.LatticeModifications.Third.CoversWide.Covers
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
# Saturation between tiers

Prove wage saturation in a small domain of deeply anchored offers
on which the settlement applies; by wide covers extend saturation
(and constant-price lattice coverage) to our domain of interest.
Thus the countable tests from the small domain detect coverage
even for us. As in the usual pressure proof (`../PressureRoots/Beat`),
use these tests for numeric saturation and growth.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open Program Campaign Wall

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p}
  [WarrantLaw.{0,0}]
  {j : Program f U l y} {w : ℝ}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field} {O : Layer Q} {M : Farm O}
  {s : Statute M C} {wt : Watcher j.r.v Q} {view : wt.view.Views j.A.slots} {L}
  {hv : j.Valid}
  (war : ∀ e, s.Warrant j.r j.A j.v (sheet hv e).surface wt view L)
include war

local notation "ward" => s.ward j.r U j.A wt view L


variable {D : Set j.sky}

/-- Wage saturation on the smaller domain,
by saturation on Home and warrant settlement invariance. -/
private lemma deep (e) (base : (sheet hv e).surface.Shelf (j.r.Home U j.A) w)
    (sound : wt.Sound j.r U j.A view D) :
    (sheet hv e).surface.Shelf D w := by
  have u := (war e).upper sound
  have u₀ := (war e).upper (wt.home j.r U j.A view)
  refine ⟨u.rich,sound.isOpen,fun {c} hc => ?_⟩
  rw [← u.toReady.tab_const u.rich c, (war e).tab_eq sound, u₀.toReady.tab_const u₀.rich c]
  exact base.height hc

variable [U.CI] [Nonempty f.Single]

public lemma saturated
    (base : ∀ e, (sheet hv e).surface.Shelf (j.r.Home U j.A) w)
    (wide : ∀ e, CoversWide hv e w)
    (radio : f.Radio.{0} l)
    (hr : j.r.Valid U j.A) (one : ∀ i, j.v.width i = 1)
    (sound : wt.Sound j.r U j.A view D)
    (sub : D ⊆ j.home) :
    Saturated j w := by
  have small (e) := deep war e (base e) sound
  have full (e) := (wide e).shelf sub (small e)
  have plays (c : ℝ) : Plays hv (fun _ => c) (fun _ => c) := by
    refine ⟨.const c,fun e => (full e).forms c,?_,?_⟩
    · have ready : (ward).Ready Set.univ :=
        (war (fun _ => Classical.ofNonempty)).proper.ready isOpen_univ
      have fee : (ward).fee ((ward).const c) = (fun _ => c) :=
        funext fun x => ready.fee_const c x trivial
      have tests := (WarrantLaw.settle.{0,0} j.r j.A j.v wt view s L).lights
        D sound ((ward).const c)
      rw [fee] at tests
      obtain ⟨ts,ct,test_sound,detect⟩ := tests
      exact PressureRoots.hears_of_tests j hv radio hr one D _ ts ct test_sound
        (fun e => detect (war e)) sub
        (fun e _ => (small e).extend_const (full e) sub)
    · rcases le_total 0 c with hc|hc
      · exact ⟨_, fun e => ((full e).height hc).le⟩
      refine ⟨0,fun e => ?_⟩
      unfold value env
      rw [Surface.env_free _ (fun _ _ => hc), Snapshot.rk_bot]
  obtain ⟨sat,grow⟩ := saturates_grows
    (fun c _ => plays c) (fun _ hc e => (full e).height hc.le)
  exact ⟨fun m c => (plays c).regular m,sat,grow⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Third
