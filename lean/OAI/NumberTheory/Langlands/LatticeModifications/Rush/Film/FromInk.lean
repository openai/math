module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.IncomePool
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff
import OAI.NumberTheory.Langlands.TwinPool

/-!
# Bounty at the source of a direct flight

A script-price measure, using bounties issued at the terminals.
It pays; in particular stamp prices are controlled. The terminal
bounties will come from booths at each end. They are for one Ordnance
and stage (not varying with the terminal). In chamber, this gives an
efficient way of collecting WT weights across direct flights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Filter Wall Lab

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R}
  {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)}
  {i : R.Pad U} {r : ℝ} {e : x.Buttons} {d : q.Dials} {s : ℕ → ℕ}
  {H : Roster} {N : Wall.Shape H} {A : Ordnance N} {t : A.ChartBook c}

open Ordnance.ChartBook

abbrev fromInk (q : Film l K S) (D : Depot K)
    (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W))
    (i : R.Pad U) (r : ℝ) {t : A.ChartBook c}
    (P : ∀ j, t.Bounty (q.terminal D c F (T j) (W j))) :
    t.Bounty (D.hub x c i) :=
  (Bounty.group V P).back (q.direct D c F T W k i) r

namespace Shot

variable (L : D.Law) (h : q.Shot e d s c F T W k i r)
include L h

theorem ink_src :
    (D.hub x c i).Staffed :=
  ⟨inferInstanceAs (Finite ↥c), _, L.base.bench h.delivers.src⟩

theorem ink_crew :
    Venue.Crew V (fun j => q.terminal D c F (T j) (W j)) :=
  ⟨h.choir.ci, inferInstanceAs (Finite ↥c), _,
    h.choir.rows.mono fun _ h => L.base.bench h⟩

variable {T₀ : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Tariff} {P : ∀ j, t.Bounty (q.terminal D c F (T j) (W j))}
    (a : ∀ᶠ j in V.f, (P j).Pays T₀)
include a

theorem ink_fleet : Bounty.Fleet V P T₀ :=
  ⟨ink_crew L h,a⟩

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

theorem ink_pays :
    (q.fromInk D c F T W k i r P).Pays T₀ :=
  (ink_fleet L h a).group_pays.back (direct_passport L h)

omit a
open AG
variable [BM (Space H.k)] [WTProgram H] {u : Dial N c}
    {P : ∀ j, (A.alcove u).Bounty (q.terminal D c F (T j) (W j))}
    (pays : ∀ᶠ j in V.f, (P j).Pays T₀)
include pays

theorem ink_income {o n m} (st : WTProgram.State A u o n m)
    (z) (a : q.Tariff D)
    (ha : ∀ᶠ j in V.f, (P j).income o n m z = a.fee c F (T j) (W j)) :
    (q.fromInk D c F T W k i r P).income o n m z =
      (r⁻¹ : ℝ) • a.collect c F T W k i := by
  let g := ink_fleet L h pays
  have eq := g.group_pays.income_back st (direct_passport L h) z (ink_src L h) g.crew.mix
  rw [g.income_pool st, Venue.pool_congr ha] at eq
  exact eq

end Shot
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
