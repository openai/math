module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Salt
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stencil

/-!
# Coupon economics

Era output over actual yearly badges in a fixed joint wheel.

* All pressure properties of Aura.
* Griddles and leakage estimates on any ultrafilter of positive-charge
  masks and ages tending to infinity. Use ONE ledger (sale) on the
  ultrafilter; allowed sales given as a parameter.
* Stencils to read coupons and also coupons plus a single unary toll;
  the probes of the former become probes of the latter after shifting
  one rectangle input by the unary fee (not merely shifting the price
  of the probe). Stencil is allowed to depend on toll.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter Custodian PIT Supply Pillar
open scoped _root_.Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l} {Ω : Mask S}

variable (r : PIT.Station I) (D : Deck r.U) (e : Eagle s Ω)
  (paint : Paint S r) (z : Booklet h b s.Pair)

section
variable (U : UFrame (ℕ × Mask S)) (u : e.O.Sale)

def Dribble : Prop :=
  ∀ {x : r.F → ℝ} {j : ℝ}, 0 ≤ x → 0 < j → e.O.wide (paint (x,j)) →
  ∀ f g p, e.O.Valid f → e.O.Valid g → f ≤ g →
    (∀ᶠ y in 𝓝 (paint (x,j)), u.leak y f g p) →
  ∀ ε : ℝ, 0 < ε → ∃ X ∈ 𝓝 x, ∃ J ∈ 𝓝 j,
    ∀ᶠ a in U.f, ∀ k ∈ J,
      let c := e.coupon a.1 a.2 k
      ∀ᶠ i in r.U.f, ∀ α, ok r D i α → r.here α.width ∈ X →
        (reg D z i α).gain (c f) (c g) ≤ (p+ε) * mass Ω a.2

def Heat : Prop :=
  ∀ {x y : r.F → ℝ} {j k : ℝ}, 0 ≤ x → 0 ≤ y → 0 < j → 0 < k →
  ∀ f g, e.O.Live (paint (x,j)) f → e.O.Live (paint (y,k)) g →
    Calendar.Cushion e.O (paint (x,j)) (paint (y,k)) f g →
  ∀ w : ℝ, 0 < w →
    ∃ (n : ℕ) (d : ℝ → ℝ) (Z : ℝ), Dimmer d ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ X ∈ 𝓝 x, ∃ Y ∈ 𝓝 y, ∃ J ∈ 𝓝 j, ∃ K ∈ 𝓝 k,
        ∀ᶠ a in U.f, ∀ j' ∈ J, ∀ k' ∈ K,
          let c := e.coupon a.1 a.2
          ∀ᶠ i in r.U.f, ∀ α β γ, ok r D i α → ok r D i β → ok r D i γ →
            CatWords α β γ → lags (D.tray i) β α →
            r.here α.width ∈ X → r.here β.width ∈ Y →
            ∃ t μ : ℝ, 0 ≤ t ∧ t ≤ Z ∧
              μ ≤ (e.O.gross (paint (y,k)) + ε) * mass Ω a.2 ∧
              (reg D z i α).Griddle (reg D z i β) (reg D z i γ)
                (holders h) (b.mul α β γ) n d
                (c j' f) (c j' (addC f w)) (c k' g) (c k' (addC g w))
                (c (j'+k') (addC (f+g) w)) w t μ

end

structure Detects (g : s.Pair → ℝ) (f : ℕ → s.Pair → ℝ) : Prop where
  entails (k) :
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α →
      (reg D z i α).gain g (g ⊔ f k) = 0
  samples (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ℕ,
    ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ‖r.here α.width‖ ≤ C →
      let m := Epic.Crate.maxFee s f
      (reg D z i α).gain m (m ⊔ g) ≤ ε

def Detector (allows : Province l → Prop) : Prop :=
  ∀ {j : ℝ}, 0 < j →
  ∀ (f : e.O.Fee), e.O.Valid f →
  ∀ side (g : e.P.O.Fee), e.P.O.Valid g →
    ∀ᶠ nj in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ a,
      let c := e.coupon nj.1 a nj.2 f
      ∃ τ : ℕ → Stencil s.q.Pair s.q.Pair,
        (∀ k, Salty s e.P allows (τ k).west ∧ Salty s e.P allows (τ k).east ∧ 0 ≤ (τ k).off) ∧
        (Detects r D z c fun k => (τ k).req (endslot s side) (endslot s !side)) ∧
        (Detects r D z (c + e.toll side g) fun k =>
          ((τ k).shift (g ∘ e.P.site s.q)).req (endslot s side) (endslot s !side))

structure Economy (offers : e.O.Sale → Prop) (allows : Province l → Prop) : Prop where
  cone : Cone r D e z
  ceiling : Ceiling r D e paint z
  bite : Bite r D e paint z
  detector : Detector r D e z allows
  bound (C : ℝ) :
    ∃ R : ℝ, ∀ᶠ i in r.U.f, ∀ α, ok r D i α → ‖r.here α.width‖ ≤ C →
      ∃ x ≤ R, (reg D z i α).Fiscal x
  picker (U : UFrame (ℕ × Mask S))
      (age : Tendsto Prod.fst U.f atTop)
      (pos : ∀ᶠ a in U.f, 0 < mass Ω a.2) :
    Heat r D e paint z U ∧ ∃ u, offers u ∧ e.Usable u ∧ Dribble r D e paint z U u

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
