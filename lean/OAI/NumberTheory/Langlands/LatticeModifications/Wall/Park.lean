module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Avenue

/-!
# PG launch through epoch geometry

Service specification: selector offers and pricing, in a fixed arcade
with era site and width direction. Any records convert to actual costs
via a linear shipment, e.g. sites reading the fees.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Arcade

variable {Z : Type*} (g : Arcade A.D S Z)

structure Active (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ) (w : S.Panel → ℝ)
    (send : (X : A.Rig) → VDivR X.farm.param →ₗ[ℝ] (Z → ℝ)) : Prop where
  labels : g.μ = μ
  vol : g.vol = R.wellVol
  scale : 0 ≤ g.scale
  gross : g.gross = g.scale * S.volume w
  pull {X Y : A.Rig} (a : X.Arrow Y) (d) : send Y (a.transplant.fee d) = send X d
  range {X : A.Rig} {d r} :
    (∀ y : X.farm.param.Touch, A.depth * y.eval d ∈ Set.Icc 0 r) →
      ∀ z, send X d z ∈ Set.Icc 0 r
  wells {X d b} : p.tells X d b → send X d = g.well b
  earns {X : A.Rig} {d} {x : ℝ} : 0 < x →
    (∀ y : X.farm.param.Touch, 0 ≤ y.eval d) →
    X.farm.hrz (x • w) - X.farm.cl d ∈ X.farm.special.gd.weak →
      g.earns x (send X d)
        (g.scale * (e.ledger.crop X).delta A.depth (X.farm.hrz (x • w)) 0 d)

end Arcade

structure Depot (S : Shape R) where
  count : ℕ
  depot : Fin count → S.Coast
  κ : ℝ
  C : ℝ

namespace Depot
variable (d : Depot S)

def ave (D : Setting R) (v : S.Depths) : Avenue D S :=
  ⟨d.count,d.depot,v⟩

structure Valid : Prop where
  apart : Pairwise (fun i j => (d.depot i).Apart (d.depot j))
  slope : 0 < d.κ
  loss : 0 ≤ d.C

end Depot

namespace Ordnance.Birch

def Park (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ)
    (d : Depot S) (U : Set (S.Panel → ℝ)) : Prop :=
  ∀ ⦃w⦄, w ∈ U →
    ∀ ⦃v : S.Depths⦄, v.Native → (∀ i j, ∃ q : ℚ, v i j = q) →
      ∀ ⦃s : ℝ⦄, 0 < s → (∀ i j, s ≤ v i j) →
      ∃ r : ℝ, 0 < r ∧ (∀ i j, r * v i j ≤ A.ceiling) ∧
        ∀ {Z : Type} (g : Arcade A.D S Z) {send}, g.Active p e μ w send →
          g.Prize (d.ave A.D v) r (s*d.κ) d.C

end Ordnance.Birch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
variable {R : Roster} {S : Shape R}

def Shines (r : Reservoir) (a : Aperture S) (d : Depot S) (U : Set (S.Panel → ℝ)) : Prop :=
  ∀ ⦃A : Ordnance S⦄, A.Tuned →
    ∀ ⦃ν e⦄, r.accept (A := A) ν e →
      ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ → ∃ p : A.Birch, p.Sells e μ a ∧ p.Park e μ d U

def Blooming (r : Reservoir) : Prop :=
  ∀ {R : Roster} (S : Shape R), ∃ a : Aperture S,
    ∀ ⦃U : Set (S.Panel → ℝ)⦄, IsCompact U → (∀ w ∈ U, S.ValidWidth w) →
      ∃ d : Depot S, d.Valid ∧ r.Shines a d U

lemma Shines.stocks {r : Reservoir} {a : Aperture S} {d U} (h : r.Shines a d U) :
    r.Stocks a := by
  intro A t ν e ac μ am
  obtain ⟨p,v⟩ := h t ac am
  exact ⟨p,v.1⟩

lemma Blooming.stocked {r : Reservoir} (h : r.Blooming) : r.Stocked := by
  intro R S
  obtain ⟨a,v⟩ := h S
  obtain ⟨d,w⟩ := v isCompact_empty (by simp)
  exact ⟨a,w.2.stocks⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
