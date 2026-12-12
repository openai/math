module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatching

/-!
# Repair prices in *Arithmetic estimates* F11 and *p-adic Schanuel*

The actual repairs acting on the input state, including steps
showing how to treat mixed auxiliaries (detailed bit moves).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL CAT Filter Topology
open scoped Alphabet unitInterval

namespace Repair

open ThetaGates
open scoped UpperHalfPlane

variable (l : Level)

abbrev signal (p : l.A) : Bool := decide (p = 0)

variable (i j : Bool)

def shear (a : l.F → ℂ) := fun f => Matrix.transvection i j (a f)

def elementary (a : l.F → ℂ) (c : l.A → ℂ) : l.Cloud :=
  fun f => ctrl (fun p => Matrix.transvection i j (c p * a f))

def hue (c : l.A → ℂ) : Mat l.Wire :=
  Matrix.diagonal (fun (p,r) => if r = i then c p else 1)

section
variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) (D : ℝ)

abbrev input : Dome F.C F.Bin (F.page n (l.F × l.Wire)) := reader F n l.F l.Wire (-D) 0 1

def moved (x : Dome F.C F.Bin (F.page n l.A)) (v : ℝ := 0) : Dome F.C F.Bin (F.page n (l.F × l.Wire)) :=
  run (F.zipG n l.F l.Wire)
    (F.flask n l.F (-D) 0 ⊠ run (F.zipG n l.A Bool) (x ⊠ quantumWire F n Bool v))

abbrev mom : Dome F.C F.Bin (F.page n l.A) := quantumWire F n l.A 1

/-- Representation of a matrix cloud; diagonal in f. -/
abbrev Valid (g : l.Cloud) (p : l.F → ComplexGL l.Wire) := ∀ f, (p f).val = g f

structure Cost (x : Dome F.C F.Bin (F.page n (l.F × l.Wire))) (g : l.Cloud) (r : ℝ) : Prop where
  unit : IsUnit g
  cost (p) : Valid l g p → dist (travel p x) x ≤ r * F.unit n

def Toll (g : l.Cloud) (r : ℝ) :=
  Cost l F n (input l F n D) g r

structure ReferenceChoice (i j : Bool) (a : l.F → ℂ) (c : l.A → ℂ) : Prop where
  phase (p) : ‖c p‖ = 1
  uni : hue l i c ∈ unitary (Mat l.Wire)
  fix : Toll l F n D (fun _ => hue l i c) 0
  adj : elementary l i j a c * (fun _ => hue l i c) =
    (fun _ => hue l i c) * elementary l i j a 1

/-- Two bit gates controlled by f, conjugated by phases on the ghost.
Cost the bit gates by moving the bit only. -/
structure Split (i j : Bool) (a : l.F → ℂ) (c : l.A → ℂ) (r : ℝ) : Prop where
  two : ∃ u v, ReferenceChoice l F n D i j a u ∧ ReferenceChoice l F n D i j a v ∧ c = u + v ∧
    elementary l i j a c = elementary l i j a u * elementary l i j a v
  bit (x) : Cost l F n (moved l F n D x) (elementary l i j a 1) (2*r)
  done : Toll l F n D (elementary l i j a c) (32*r)

abbrev exposed (x : Dome F.C F.Bin (F.page n l.A)) :=
  Shows 0 x (stackKey F n (signal l))

structure Prices : Prop where
  gates (g) : IsUnit g ↔ ∃ p, Valid l g p
  acts (g p) : Valid l g p → (block p).val = ctrl g
  start : moved l F n D (mom l F n) 1 = input l F n D
  bit (x) : dist (moved l F n D x 1) (moved l F n D x) ≤ 4 * F.unit n
  pressDist (x) :
    dist (moved l F n D (mom l F n)) (moved l F n D x) = dist (mom l F n) x
  light : ∃ x, exposed l F n x ∧ dist (mom l F n) x ≤ 4 * F.unit n
  coded [NegligiblePermutation] [Alphabet l.A] :
    let x := press n (signal l) 0 1
    exposed l F n x ∧ dist (mom l F n) x ≤ 4 * F.unit n
  test {d r} (hr : 1 ≤ r) (h : l.Test d F.k r) :
    (∀ x, exposed l F n x → Cost l F n (moved l F n D x) (l.test d) (2*r)) ∧
    Toll l F n D (l.test d) (32*r)
  shear {i j : Bool} (h : i ≠ j) {a} {r : ℝ} (hr : 1 ≤ r)
    (bill : Tab (shear l i j a) ((r*F.k)^2)) (c) (hc : ∀ p, ‖c p‖ ≤ 1) :
    Split l F n D i j a c r

structure Gap (g h : l.Cloud) (r : ℝ) : Prop where
  units : IsUnit g ∧ IsUnit h
  bound (p q) : Valid l g p → Valid l h q →
    dist (travel p (input l F n D)) (travel q (input l F n D)) ≤ r * F.unit n

/-- Standalone surgery cost including all individual actual repair tolls. -/
def Switch : Prop :=
  ∀ {τ : ℍ} {w : l.Half} {d L Φ G}, 1 ≤ d → l.Patch τ w d L Φ →
    ∀ {ζ} {C : ℝ}, 1 ≤ C →
      let r := l.pressure τ ζ F.k C
      l.Tags τ w d L Φ G ζ F.k C r →
        1 ≤ r ∧
        Toll l F n D (l.test (l.starter τ ζ)) (32*r) ∧
        (∀ s ∈ L, Toll l F n D (l.pin Φ ζ s) (32*r)) ∧
        Toll l F n D (l.test (l.hem τ ζ)) (32*r) ∧
        Gap l F n D (l.basket (l.old τ w) ζ) (l.basket G ζ)
          (l.pressure τ ζ F.k (32*(d+2)*C))

end

end Repair

open ThetaGates Repair

/-- Pricing the repairs. -/
class LoopPrice : Prop where
  pays (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    Prices l F n D ∧ Switch l F n D
  moves (C : ℝ) (hC : 1 ≤ C) :
    ∃ E : ℝ, 1 ≤ E ∧
    ∀ᶠ k in atTop, ∀ (l : Level) [InterpolationSystem] [Digit] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] (n : ℕ) (D : ℝ), 0 ≤ D → F.k = k →
    ∀ {r : ℝ},
      (∀ g, 1 ≤ r → IsUnit g → l.Factor k C r g → Toll l F n D g (E*r)) ∧
      (∀ g h, l.Morph k C r g h → Gap l F n D g h (C*(E*r)))

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
