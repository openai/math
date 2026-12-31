module

public import OAI.NumberTheory.Langlands.Mask.Tiny
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Griddle

/-!
# Endpoints and pressure

Properties inside each applicable era. Eventualities over the eras hold
for all actual expenditures (payOK badges) within the era.

Aperture can vary locally on transition to coupons. Mask always restricted
to the ambient imprint `Ω`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter Custodian PIT Supply Pillar
open scoped _root_.Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l} {Ω : Mask S}

abbrev ok (r : PIT.Station I) (D : Deck r.U) (i : I) :=
  payOK r.F (D.tray i)

abbrev reg {U : UFrame I} (D : Deck U) {X : Type*} (z : Booklet h b X)
    (i : I) := z.wallet (D.epoch.inn i)

abbrev Paint (S : FieldSetup F) (r : PIT.Station I) :=
  ((r.F → ℝ) × ℝ) →ₗ[ℝ] S.clock.PeakWidth

variable (r : PIT.Station I) (D : Deck r.U) (e : Eagle s Ω)
  (paint : Paint S r) (z : Booklet h b s.Pair)

def endpt (side : Bool) (f : e.P.O.Fee) (a : Mask S) (j t : ℝ) :=
  e.toll side f + link s (Ω ⊓ a) j t

structure Cone : Prop where
  nest (side) (f) (hf : e.P.O.Valid f) (a) {j t T : ℝ} (hj : 0 ≤ j)
      (ht : 0 ≤ t) (hle : t ≤ T) :
    let L := endpt e side f a j
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ∃ E,
      (reg D z i α).Full (L T) E ∧ (reg D z i α).Full (L T ⊔ L t) E
  convex (side) (f) (hf : e.P.O.Valid f) (a) {j t d : ℝ} (hj : 0 ≤ j)
      (ht : 0 ≤ t) (hd : 0 ≤ d) :
    let L := endpt e side f a j
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α →
      (reg D z i α).gain (L t) (L (t+d)) ≤
      (reg D z i α).gain (L (t+d)) (L (t+d+d))
  displacement (side) (f) (hf : e.P.O.Valid f) (w : ℝ) {j : ℝ} (hj : 0 < j) :
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      let T := e.depth nj.1
      let L := endpt e side f a ((yaw nj.1 : ℝ) * nj.2 + w / T) T
      let c := e.coupon nj.1 a nj.2 (addC (e.via side f) w)
      ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ∃ E,
        (reg D z i α).Full L E ∧ (reg D z i α).Full (e.toll side f ⊔ c) E

def Ceiling : Prop :=
  ∀ {x : r.F → ℝ} {j : ℝ}, 0 ≤ x → 0 < j → e.O.wide (paint (x,j)) →
  ∀ ε : ℝ, 0 < ε → ∃ s ∈ 𝓝 x,
    ∀ᶠ n in atTop, ∀ a, ∀ᶠ i in r.U.f, ∀ α, ok r D i α → r.here α.width ∈ s →
      (reg D z i α).gain (e.coupon n a j 0) (e.coupon n a j (addC 0 1)) ≤
        mass Ω a * (e.O.gross (paint (x,j)) + ε)

def Solid (α : Badges) (u : r.F → ℝ) : Prop :=
  ∃ β ⊆ α, u ≤ r.here β.width ∧ ∃ k, ∀ a ∈ β, a.lane = k

def Bite : Prop :=
  ∀ {x : r.F → ℝ} {j : ℝ}, 0 ≤ x → 0 < j → e.O.wide (paint (x,j)) →
  ∀ ε : ℝ, 0 < ε → ∀ tc : ℝ, 0 < tc →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ᶠ a in Mask.tiny, 0 < mass Ω a →
      ∃ t d : ℝ, 0 < t ∧ t ≤ tc ∧ 0 < d ∧ d < j ∧
        ∀ᶠ i in r.U.f, ∀ α, ok r D i α → Solid r α ((1 - δ) • x) →
          (d*t) * mass Ω a * (e.O.gross (paint (x,j)) - ε) ≤
          (reg D z i α).gain (link s (Ω ⊓ a) (j-d) t) (link s (Ω ⊓ a) j t)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
