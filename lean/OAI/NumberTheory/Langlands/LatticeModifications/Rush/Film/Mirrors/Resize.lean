module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Dues
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Mirror
import OAI.NumberTheory.Langlands.BUP.Via

/-!
# Pose fare and wages may be on different scales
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

variable [Price.InitialAPI] [BookLaw]


open scoped Topology

theorem Mirrors.resize {u : J → ℝ}
    (h : q.Mirrors D c F T T' W k i u)
    {v} (sol : Venue.Solvent V (q.collection D V c F T W).A v)
    {v'} (sol' : Venue.Solvent V (q.collection D V c F T' W).A v')
    {p : J → ℝ} {ρ} (lim : Tendsto p V.f (𝓝 ρ)) (nz : ρ ≠ 0)
    (pay : ∀ᶠ j in V.f, ∀ f, q.Swings D c F (T j) (T' j) (W j) (u j) f →
      f.pull (v' j) = p j • v j) :
    q.dues D c F T' W k i v' = ρ • q.dues D c F T W k i v := by
  obtain ⟨f,s,w⟩ := h
  have row := s.cheap.via.collect sol.valid sol'.valid sol.summable sol'.summable
    tendsto_id nz lim ((pay.and w).mono fun _ b => b.1 _ b.2)
  have price := (DG.DMap.collect_eq_iff _ _ _ nz).mp row
  have e := s.eq
  erw [Category.id_comp] at e
  unfold dues Venue.bill
  erw [e, sol'.charge.pull_comp, price]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
