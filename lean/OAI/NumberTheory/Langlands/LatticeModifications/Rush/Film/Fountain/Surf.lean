module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual

/-!
# Bounty campaign flow motion ABI
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {W : J → ℝ}
variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U}
  {b : U.Branch (stage V)}

namespace Fountain

open Wall.Ordnance.ChartBook.Bounty

variable {M : Seal.Mode}

/-- Zipped through the branch. -/
structure Surf (f : q.Fountain (bareDepot K M)) (border : Legend.Patch l)
    (W : J → ℝ) (k : Shift x b (q.finalYears W)) : Prop where
  rise {c F y n} {t : Terrain l y} {B C : Forecourt l} {A : B.Stage c} {A' : C.Stage F}
      {γ d s i j h} (r : ℝ) :
    Source border A t n → Source border A' t n →
    q.Reach M γ d s c F (fun _ => t) W k i j h →
    Delivers (calls B C .still) (c.extendTo F)
      (f.flow A t W k i r) (f.flow A' t W k j r) h 1
  round {c y y' n} {t : Terrain l y} {t' : Terrain l y'}
      {B C : Forecourt l} {A : B.Stage c} {A' : C.Stage c}
      {γ d s i fare} {r r' : ℝ} {jog : g.Jog} :
    Source border A t n → Source border A' t' n →
    jog.Runs c t t' n →
    q.Gybe (bareDepot K M) γ d s c (fun _ => t) (fun _ => t') W k i fare →
    r' = fare * r →
    Delivers (calls B C jog) LinearMap.id
      (f.flow A t W k i r) (f.flow A' t' W k i r') (𝟙 _) 1

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
