module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual

/-!
# Annual station wages are reefed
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

def chest (f : q.Fountain D) (A : B.Stage c) (t : Terrain l y) (W : J → ℝ) :
    q.Locker D c W A.book := ⟨fun j => f.spring A t (W j)⟩

lemma flow_draw (f : q.Fountain D) (A : B.Stage c) (t : Terrain l y) (z : ℝ) :
    f.flow A t W k i z = (f.chest A t W).draw (fun _ => t) k i z := rfl

omit [Serre.Available] in
lemma Source.top (h : Source border A t n) (fit : t.Fits F)
    {u m} (hu : q.Top c F t u m) : Well q border A t n u m :=
  ⟨h, hu.covers, ⟨F,fit,hu.under⟩, hu.ok⟩

omit [Serre.Available] in
lemma runsStill : FieldSetup.Jog.Runs .still c t t n :=
  ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩

omit [Serre.Available] in
lemma callsStill (x y) (h : calls B B .still x y) : x = y := by
  obtain ⟨z,z',hz,rfl,rfl⟩ := h
  exact congrArg _ (eq_of_heq hz.2)

theorem Annual.ready (a : f.Annual border) (h : Source border A t n)
    (fit : t.Fits F) (ev : ∀ᶠ j in V.f, 1 ≤ W j) :
    (f.chest A t W).Ready V F (fun _ => t) where
  stable := by
    obtain ⟨T,p⟩ := a.pays
    exact ⟨T c, ev.mono fun _ w _ _ hu => (p.spring (h.top fit hu) w).toStable⟩
  carries := ev.mono fun _ w _ _ _ _ hu hv le _ aug =>
    Delivers.carries (Duet.enlarge
      (a.delivers (h.top fit hu) (h.top fit hv) w le aug runsStill) callsStill)

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
