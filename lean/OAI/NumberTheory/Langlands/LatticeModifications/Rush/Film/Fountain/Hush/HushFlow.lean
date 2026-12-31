module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Hush
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Stack
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk

/-! # From a hushed booth to a calm stream -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission _root_.Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

namespace Fountain

open Ordnance.ChartBook _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory

variable {border : Legend.Patch l} {M : Seal.Mode} {f : q.Fountain (bareDepot K M)}
  {T : Face → _root_.OAI.NumberTheory.Langlands.LatticeModifications.Tariff} {t : Terrain l y} {A : B.Stage c} {n : ℕ}
  {W : J → ℝ} {k : Shift x b (q.finalYears W)}
  {i : R.Pad U} {r : ℝ} {e : x.Buttons} {d : q.Dials} {s : ℕ → ℕ}

variable [BareLaw] [DayLaw] [BookLaw] [Price.InitialAPI] [SealLaw] [VigilAPI]

theorem Hush.flow_calm (h : f.Hush A t) (p : f.Pays border T)
    (hs : Source border A t n) (hw : Tendsto W V.f atTop)
    (shot : q.Shot e d s c c (fun _ => t) W k i r)
    (reap : (q.finalYears W).Reaped (W := V) (Z := fun _ => frame) M
      (.id _) c (q.finalPad V c (fun _ => t)).data) :
    (f.flow A t W k i r).Calm := by
  have ps : (Bounty.group V (fun j => f.spray A t (W j))).Pays (T c) :=
    (Shot.ink_fleet (bareLaw K M) shot
      ((hw.eventually (eventually_ge_atTop 1)).mono fun _ => p.spray hs)).group_pays
  let D := bareDepot K M
  let j₀ := q.finalPad V c (fun _ => t)
  apply (ps.stack_one (D.dispatch k (q.finalPatch fun _ => t) c c i j₀)
      (D.scan (W := V) (Z := fun _ => frame) (q.finalYears W) (.id _) c j₀.data) r).calm
  obtain ⟨a,eqn,lit⟩ := h
  rw [eqn]
  apply shot.choir.scan_calm reap (fun j => a (W j))
  intro z hz
  obtain ⟨m,δ,g,b⟩ := lit z hz
  exact ⟨m,δ ∘ W,g.comp hw,hw.eventually b⟩

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
