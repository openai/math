module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
public import OAI.NumberTheory.Langlands.CutsPi

/-!
# Averaged pairs

These interpret two copies of the station algebra, with horizontal cuts in
common; the bridge is an interpretation of the prime-indexed product of
the wheels. Low/high correspond to wheel positions 0 and 1 on strong cuts. By
taking indicators of sets of primes in that product one can work in sectors
of any chosen finite labeling. Compare P8. Only unary optimization
is requested.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
open ArithmeticIntersections.Packet

variable {t : Terrain} (D : Desk t)

/-- Prime-indexed sheets on the wheels. -/
abbrev roll := RawPP.pi fun p => (D.wheel p).toRawPP

open scoped Classical in
/-- Prime events on the sheets. -/
def sector (z : Set t.good) (a : Mat) : D.roll.pred a :=
  fun p => if p ∈ z then (⊤ : (D.wheel p).pred a) else ⊥

/-- An averaged-pair interpretation. The bridge is rank-contractive
for the sup metric and prime events centralize the whole ambient. -/
structure Pair where
  ambient : Palette
  low : D.F.Emb ambient
  high : D.F.Emb ambient
  horizontal {a} (x : D.H.pred a) : low (D.hf x) = high (D.hf x)
  bridge : D.roll.Hom ambient.toRawPP
  low_sf {a} (x : D.S.pred a) :
    low (D.sf x) = bridge (fun p => D.read p 0 x)
  high_sf {a} (x : D.S.pred a) :
    high (D.sf x) = bridge (fun p => D.read p 1 x)
  bound {a} (x : D.roll.pred a) (c : ℝ) :
    (∀ p, rk (x p) ≤ c) → rk (bridge x) ≤ c
  central (z : Set t.good) {a} (x : ambient.pred a) :
    x ⊓ bridge (D.sector z _) ⊔ x ⊓ bridge (D.sector zᶜ _) = x
  /-- Low controls (strong high splits weak low). -/
  switch_low (z : Set t.good) {u v : D.S.Single} {x : D.F.Single}
      (h : ∀ p ∈ z, D.Switch p 1 u v x) :
    let y := low x ⊓ bridge (D.sector z _)
    y ⊓ high (D.sf u) ⊔ y ⊓ high (D.sf v) = y
  /-- High controls (strong low splits weak high). -/
  switch_high (z : Set t.good) {u v : D.S.Single} {x : D.F.Single}
      (h : ∀ p ∈ z, D.Switch p (-1) u v x) :
    let y := high x ⊓ bridge (D.sector z _)
    y ⊓ low (D.sf u) ⊔ y ⊓ low (D.sf v) = y

namespace Pair

variable {D} (q : D.Pair)

/-- Weighted low-to-high overlap objective with price `s`. -/
def score {ι : Type} [Fintype ι] (x : ι → D.F.Single) (w : ι → ℝ)
    (s : ℝ) (y : D.F.Single) : ℝ :=
  (∑ i, w i * rk (q.low (x i) ⊓ q.high y)) - s * rk y

/-- The low-to-high overlap maximum can be attained with a horizontal high choice. -/
def Optimal : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → D.F.Single) (w : ι → ℝ) (_ : ∀ i, 0 ≤ w i)
    (s : ℝ), ∃ z : D.H.Single, ∀ y, q.score x w s y ≤ q.score x w s (D.hf z)

/-- Restricted optimality used with horizons. -/
def StrongOptimal : Prop :=
  ∀ (x : D.S.Single) (s : ℝ), ∃ z : D.H.Single, ∀ y : D.F.Single,
    rk (q.low (D.sf x) ⊓ q.high y) - s * rk y ≤
      rk (q.low (D.sf x) ⊓ q.high (D.hf z)) - s * rk z

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
