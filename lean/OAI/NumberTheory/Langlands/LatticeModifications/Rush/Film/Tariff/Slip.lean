module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
public import OAI.NumberTheory.Langlands.Staging
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Guide

/-!
Receipt for a metered hitch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {V : UFrame J}
  {M : Type*} {R : Script} {x : Year K R} {b : U.Branch V} {m : J → M}
  {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {a : q.Tariff D} {e : x.Buttons}
  {k : Hitch M x q.year} {α : k.Guide} {r : ℝ}
  {i : (R.theme I).Pad U}

abbrev convey (k : Hitch M x q.year) (b : U.Branch V) (m : J → M) (W : J → ℝ) :=
  k.shift (staged b) (m ∘ Sigma.fst) (W ∘ Sigma.fst)

structure Slip (a : q.Tariff D) (α : k.Guide) (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (c F : Face) (b : U.Branch V) (m : J → M)
    (T : J → Terrain l y) (W : J → ℝ) (i : (R.theme I).Pad U) (r : ℝ) : Prop where
  ready : α.Ready (staged b) (m ∘ Sigma.fst) (W ∘ Sigma.fst)
  receipt : a.Receipt (fun _ => e) d s c F T W (convey k b m W) i r

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
