module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellWarp

/-!
# Detector laws for individual slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake MGL Compression ArithmeticIntersections.Meters EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool}

/-- Constants of a detector argument. -/
structure Arena (l : S.Scope p) where
  n : ℕ
  D : Set (AutoSpace S.n F)
  U : Set l.J
  big : ℝ
  gap : ℝ
  err : ℝ
  cost : ℝ
  tol : ℝ
  small : ℝ

def Arena.Allows (a : Arena l) (x : q.Site s) : Prop :=
  x.plate.Thick a.n ∧ x.label ∈ a.D

variable {K : LabelKit} {G : Geo K}

structure Combat {A : Lab K} (a : Arena l) (d : S.Dial) (b : Option S.clock.Aux)
    (j : ℝ) (z : q.Site s → RayBeam (State G A))
    (r ρ W E : ℝ) : Prop where
  weight : 0 < W
  energy {x} : a.Allows x → ρ * (z x).variance = E
  contact {x y} : a.Allows x → a.Allows y →
    ∀ {g}, g ∈ S.chart.cube (a.small * r) →
      ∀ {t}, 0 ≤ t → (x.path d b j).See (y.path d b j) (S.move b g)⁻¹ t →
        ρ * dist ((z x).point t) ((z y).point t)^2 ≤ t^2 * (W * a.tol)
  clash {x y} : a.Allows x → a.Allows y →
    ∀ {w : l.Window}, w.2.1 ∈ a.U → w.1 ∈ S.chart.cube (a.small * r) →
      (x.window w).Common y →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t^2 * (W * ((x.window w).mismatch y d b j / 2 - a.tol)) ≤
        ρ * dist ((z x).point t) ((z y).point t)^2
  negative {I : Type} (x : I → q.Site s) (i : I) : (∀ k, a.Allows (x k)) →
    ∀ {g : ℝ}, (g ≤ -a.err ∨
        (g ≤ a.gap ∧ b = none ∧ ∀ k, k ≠ i → ¬ Site.Shadow a.U (a.big*r) (x i) (x k))) →
      NegativeTest ρ E (W * a.cost) (W * g) 0 (fun k ↦ (z (x k)).point) i

/-- Message allowing a detector at resolution r. One overhead L covers focus and
the constant-factor loss in usable bandwidth. -/
def ClearTone {ι : Type} [Fintype ι] {M : Lab finiteKit}
    (m : Micro) (L k₀ r : ℝ) (z : Msg ι Unit M) : Prop :=
  r ∈ Set.Icc 0 1 ∧ z.Focus L r ∧ z.smooth = none ∧
    ∃ k ≥ k₀, RipeAt m k z ∧ ∀ i, z.σ i ≤ L * k * r

def Arena.Armed (a : Arena l) (B L k₀ : ℝ) (m : Micro) : Prop :=
  ∀ {q : l.Quake} {s} {t : S.clock.Color}, Ordered p q.shape s t → ‖t‖ ≤ B →
    ∀ (v) (b) (j) {M : Lab finiteKit} {r} {z : Msg (S.Idx b) Unit M},
      ClearTone m L k₀ r z →
      ∀ {K : LabelKit} {G : Geo K} {R : RateAtlas K} {Q : Choir R G p},
        Q.Valid → ∀ (w : PosReal) {ρ}, 0 < ρ →
        Combat a (S.dial t v) b j
          (fun x : q.Site s ↦ (Q.sing m z (x.path (S.dial t v) b j)).take w)
          r ρ (ρ * w) (ρ * w * z.disp (G.pull (R 1)) 1)

def ArmedLaw (l : S.Scope p) : Prop :=
  ∀ n B, ∃ U : Set l.J, 1 ∈ U ∧ IsCompact U ∧
    ∀ L : ℝ, 0 < L →
    ∃ big > 0, ∃ gap > 0, ∀ err > 0, ∃ cost > 0, ∀ tol > 0, ∃ small > 0,
    ∀ D, IsCompact D → ∃ k₀,
      ∀ᶠ m in comap Micro.M atTop,
        Arena.Armed (l := l) ⟨n, D, U, big, gap, err, cost, tol, small⟩ B L k₀ m

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
