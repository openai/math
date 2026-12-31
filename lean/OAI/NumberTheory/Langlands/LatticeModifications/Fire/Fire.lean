module

public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.Twine
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle
public import OAI.NumberTheory.Langlands.CubeGap

/-!
# Bare badge cubes

Criterion for all bare Koszul prices before passing to a station.
Inventory fixed per Era.

Prices are recorded on the raw passive cube; scale *not* changed for
the common carrier. The balance is layer rank minus differential prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire

open Supply Vacuum Mirror Cube Filter
open scoped Ac

variable {n : ℕ}

section

variable {N : Ac.{0}} (c : Cost N)

def incoming (X : Vtx n → N) (e : ∀ s t, Edge s t → Mor (X s) (X t)) :
    ℕ → ℝ
  | 0 => 0
  | k+1 => c.cost (diff X e k)

def balance (X : Vtx n → N) (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (k : ℕ) :=
  c.rank (bipro fun s : Layer n k => X s) - incoming c X e k - c.cost (diff X e k)

variable [Tensor N]

def Open (rank : N → ℝ) {Y : N} (x : Spigot Y) :=
  ∃ V, ∃ v : Spigot V, ∃ f : Mor V Y, (∃ g, g ≫ₐ f = aid _) ∧
    v.Rotor rank ∧ v.post f = x

section

variable {α : Type} (b : Book N α)
  {Y : Fin n → Finset α} (A : Vtx n → Finset α)
  (r : Mixer fun j => b.v (Y j))

def bolt (s t : Vtx n) (h : Edge s t) :=
  Palet.plug (r.send h.step.choose) (b.mul (A s) (Y h.step.choose) (A t))

def presses (k : ℕ) :=
  balance c _ (bolt b A r) k

end

def Wind (b : Book N Badge) (rank : N → ℝ) (m : ℕ)
    (Y : Fin n → Badges) (r : Mixer fun j => b.v (Y j)) :=
  ∃ x, r.Runs rank x ∧ ∀ j,
    b.Twisted (fun B z => Open rank z ∧ m • Badges.width B = (Y j).width) m (Y j) (x j)

end

/-- Bare cube enquiry. The edges ensure all the required disjointness.
The width slots of the axes can be fewer than the source slots. -/
structure Hand (S : Shelf) (T : Finset ℕ) (A : Vtx n → Badges)
    (Y : Fin n → Badges) : Prop where
  sub : ∀ s, A s ⊆ S.inventory
  step : ∀ s t j, Step s t j → CatWords (A s) (Y j) (A t)
  lag : ∀ j, S.Lags (Y j) (A ⊥)
  same : ∀ i j, (Y i).width = (Y j).width
  slots : ∀ j, (Y j).slots = T

def Ashes {I : Type} (U : UFrame I) (S : Shelf) (d : ℕ) (r : I → RateCard)
    {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    (c : ∀ i, Cost (N i)) (b : ∀ i, Book (N i) Badge) :=
  ∀ {n} T (A : Vtx n → Badges) Y, Hand S T A Y → d * T.card < n →
    ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      ∀ᶠ i in U.f, ∀ p, Wind (b i) (c i).rank m Y p →
        ∀ k, presses (c i) (b i) A p k ≤ ε * (r i).unit (A ⊥)

section

variable {N C : Ac.{0}} [Abel C] [Measured C]

structure View (c : Cost N) (F : AF N C) (w : ℝ) : Prop where
  rank (X) : len _ (F X) = c.rank X * w
  cost {X Y} (f : Mor X Y) : (len _).sb (F.map f).range = c.cost f * w

def Law (c : Cost N) (F : AF N C) (w : ℝ)
    (X : Vtx n → N) (e : ∀ s t, Edge s t → Mor (X s) (X t)) :=
  ∀ k,
    len _ (gap (fun s => F (X s)) (fun s t h => F.map (e s t h))
      (fun _ => ⊤) (fun _ => ⊥) k) =
        balance c X e k * w

end

class GapKit : Prop where
  raw {N C : Ac.{0}} [Abel C] [Measured C]
    {c : Cost N} {F : AF N C} {w} :
    View c F w → ∀ {n} (X : Vtx n → N) (e : ∀ s t, Edge s t → Mor (X s) (X t)),
      (∀ k, diff X e k ≫ₐ diff X e (k+1) = 0) → Law c F w X e
  bolt_zero {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
    {b : Book N α} {G : Finset α}
    {n} {A : Vtx n → Finset α} {Y : Fin n → Finset α} {r : Mixer fun j => b.v (Y j)}
    {ρ x} :
    b.Valid G → (∀ s, A s ⊆ G) → (∀ s t j, Step s t j → CatWords (A s) (Y j) (A t)) →
    r.Runs ρ x → ∀ k, diff _ (bolt b A r) k ≫ₐ diff _ (bolt b A r) (k+1) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Fire
