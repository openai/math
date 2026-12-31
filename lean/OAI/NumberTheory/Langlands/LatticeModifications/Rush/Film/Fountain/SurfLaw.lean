module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Locker.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Locker.Hoist
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# The surf law from annual wages
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}
variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}

namespace Fountain

open Wall.Ordnance.ChartBook.Bounty

variable {border : Legend.Patch l} {B C : Forecourt l}
    {A : B.Stage c} {t : Terrain l y} {t' : Terrain l y'} {n : ℕ}
    {M : Seal.Mode} {f : q.Fountain (bareDepot K M)}

omit [Serre.Available] in
private lemma short {u m} (h : q.Top F F t u m) (le : c ⊆ F) : q.Top c F t u m :=
  { h with covers := fun a ha => le.trans (h.covers a ha) }

private lemma reel (a : f.Annual border) (ev : ∀ᶠ j in V.f, 1 ≤ W j)
    {A' : C.Stage F} (h : Source border A t n) (h' : Source border A' t n) (le : c ⊆ F) :
    Locker.Reel V (f.chest A t W) (f.chest A' t W) (fun _ => t) (calls B C .still) where
  left := a.ready h h'.fits ev
  right := a.ready h' h'.fits ev
  offers := ev.mono fun _ w _ _ hu =>
    a.offers (h.top h'.fits (short hu le)) (h'.top h'.fits hu) w le_rfl
      (.self _ le (h.active.slots.trans h'.active.slots.symm)) runsStill

private lemma hoist (a : f.Annual border) (ev : ∀ᶠ j in V.f, 1 ≤ W j)
    {A' : C.Stage c} {fare} (h : Source border A t n) (h' : Source border A' t' n)
    {jog : g.Jog} (run : jog.Runs c t t' n) :
    Locker.Hoist V (f.chest A t W) (f.chest A' t' W)
      (fun _ => t) (fun _ => t') (calls B C jog) fare where
  left := a.ready h h.fits ev
  right := a.ready h' h'.fits ev
  delivers := ev.mono fun _ w _ _ _ _ hu hv eq _ aug =>
    a.delivers (h.top h.fits hu) (h'.top h'.fits hv) w eq.le aug run

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [DayLaw] [SealLaw]

theorem Annual.surf (a : f.Annual border) (ev : ∀ᶠ j in V.f, 1 ≤ W j)
    (law : (bareDepot K M).Law) (tell : Tells K M) :
    f.Surf border W k where
  rise z h h' p := by
    rw [flow_draw, flow_draw]
    exact (reel a ev h h' p.facts.2.1).raise law tell p z
  round h h' run p hz := by
    rw [flow_draw, flow_draw]
    exact (hoist a ev h h' run).turn law p hz

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
