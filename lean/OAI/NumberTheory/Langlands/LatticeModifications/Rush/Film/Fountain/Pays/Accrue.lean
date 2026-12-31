module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Banquet
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk

/-! # Flowing a salary through a direct shot -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

namespace Fountain.Pays

variable {border : Legend.Patch l} {f : q.Fountain D} {T : Face → _root_.OAI.NumberTheory.Langlands.LatticeModifications.Tariff}
  {t : Terrain l y} {A : B.Stage c} {j : ℕ}
  {W : J → ℝ} {k : Shift x b (q.finalYears W)}
  {i : R.Pad U} {r : ℝ} {e : x.Buttons} {d : q.Dials} {s : ℕ → ℕ}

theorem pays_ae (u : f.Pays border T)
    (hw : Tendsto W V.f atTop) (hs : Source border A t j) :
    ∀ᶠ j in V.f, (f.spray A t (W j)).Pays (T c) :=
  (hw.eventually (eventually_ge_atTop 1)).mono fun _ => u.spray hs

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]
    (u : f.Pays border T) (L : D.Law)
    (shot : q.Shot e d s c c (fun _ => t) W k i r) (hw : Tendsto W V.f atTop)
include u L shot hw

theorem flow (hs : Source border A t j) :
    (f.flow A t W k i r).Pays (T c) :=
  Shot.ink_pays L shot (u.pays_ae hw hs)

open AG

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]

theorem income_flow {Q : l.Quake} {h : Q.SoundWave} {A : Ordnance (Q.form h)}
    {table : Q.Table h A} {paint}
    (hs : Source border (table.plain c paint) t j)
    {o n m} (st : WTProgram.State A (Q.dial h c paint) o n m)
    (z) (a : q.Tariff D)
    (ha : ∀ᶠ j in V.f,
      (f.spray (table.plain c paint) t (W j)).income o n m z = a.fee c c t (W j)) :
    (f.flow (table.plain c paint) t W k i r).income o n m z =
      (r⁻¹ : ℝ) • a.collect c c (fun _ => t) W k i :=
  Shot.ink_income L shot (u.pays_ae hw hs) st z a ha

end Fountain.Pays
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
