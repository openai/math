module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Tell
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Mirror

/-!
# Geometric witnesses for raising and turning wages
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A A' : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}

/-- Raise visibility through common fare. -/
def Reach (q : Film l K S) (o : Seal.Mode)
    (γ : TempoBand (stage V)) (d : q.Dials) (s : ℕ → ℕ)
    (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i j : R.Pad U)
    (f : ((bareDepot K o).hub x c i).C ⟶ ((bareDepot K o).hub x F j).C) : Prop :=
  ∃ β e A A' r r',
    q.Finale β γ e d s A c T W k r ∧
    q.Finale β γ e d s A' F T W k r' ∧
    A.Fits β c c i ∧ A'.Fits β c F i ∧ A'.Fits β F F j ∧
    i.tempo ≤ j.tempo ∧
    Glimpse c F ∧ c.Nonempty ∧ r' c = r' F ∧
    (x.stage U).Admits o c F j.data ∧
    (bareDepot K o).walk x A' c F i j ≫ (bareDepot K o).enter U x c F j.data = f

lemma Reach.facts {o j f} (h : q.Reach o γ d s c F T W k i j f) :
    c.Nonempty ∧ c ⊆ F ∧ q.Active γ d s F T W :=
  let ⟨_,_,_,_,_,_,_,a,_,_,_,_,g,n,_⟩ := h
  ⟨n,g.le,a.active⟩

/-- Turn with a known fare at the station. -/
structure Gybe (q : Film l K S) (D : Depot K)
    (γ : TempoBand (stage V)) (d : q.Dials) (s : ℕ → ℕ)
    (c : Face) (T : J → Terrain l y) (T' : J → Terrain l y') (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) (fare : ℝ) : Prop where
  left : q.Active γ d s c T W
  right : q.Active γ d s c T' W
  ne : c.Nonempty
  nz : fare ≠ 0
  mirrors : q.Mirrors D c c T T' W k i (fun _ => fare)

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
