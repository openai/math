module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Arithmetic
public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsMotion
public import OAI.NumberTheory.Langlands.AG.OrbitSpace
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Statement of P4's orbit theorem

`OrbitTheorem` bundles the conclusions of `thm:orbit`.
Formulated over all ground fields as in the manuscript, i.e. algebraically
closed. "Geometric" refers to points over such fields.

* `Arithmetic` part (from `Orbits.Arithmetic`) includes classification,
  the slope conventions and sharpness.
* `Crystalline`: recognition of slopes from truncated frames (meaning of
  lifted frames: `Orbits.Represents`); neutrality; bounded trivialization
  in basic case; closed locus characterized by slope zero.
* `OnOrbit`: considers the frame-change action of sufficiently rich
  finite jets. Slope invariance, unipotence of the connected stabilizer
  and orbit dimension. For unipotence we use the criterion that geometric
  points are killed by a power of p; we also give containment in the
  congruence kernel as in the manuscript.
* `Low` repeats dimension information, including ≥n for nonbasic in
  the neutral case, for convenient later use.

`DimensionCounts` is auxiliary (ambient dimensions, effect of raising
the level on dimensions). Here separately.
-/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ}
    {A B : CommAlgCat.{0} k}
namespace Orbits
open uAtlas

variable (p k σ w)

def basicStd (l : ℕ∞) : Set (std p k σ w l).Pt :=
  ptMap (embedStd ..) ⁻¹' basic p k σ w l

structure Crystalline (l D : ℕ) : Prop where
  pos : 0 < l
  lifts (x : std p k σ w l (CommAlgCat.of k k)) : ∃ b, Represents x b
  neutral {x : std p k σ w l (CommAlgCat.of k k)} {b q} :
    Represents x b → HasSlopes σ b⁻¹ q → (Balanced q ↔ Neutral σ w)
  closed : IsClosed (basicStd p k σ w l)
  basic {x : std p k σ w l (CommAlgCat.of k k)} {b} :
    Represents x b → (Basic σ b⁻¹ ↔ ratPt x ∈ basicStd p k σ w l)
  bounded {x : std p k σ w l (CommAlgCat.of k k)} {b} :
    Represents x b → ratPt x ∈ basicStd p k σ w l → ∃ H, b⁻¹ * Gauge.F σ H = H ∧ H.Bounded D
  precision {x : std p k σ w l (CommAlgCat.of k k)} {b b' q} :
    Represents x b → Represents x b' → HasSlopes σ b⁻¹ q → HasSlopes σ b'⁻¹ q

variable {p k σ w}

structure OnOrbit (hr : Room w l u) (pos : 0 < (u : ℕ∞))
    (x : (std p k σ w l).BasePts) : Prop where
  invariant (g : (jetPerf p k n E u).BasePts) {b b' q} :
    Represents x b → Represents ((actStd _ _ _ _ hr pos).act g x) b' →
    HasSlopes σ b⁻¹ q → HasSlopes σ b'⁻¹ q
  unipotent (g : (jetPerf p k n E u).BasePts) :
    ratPt g ∈ connectedComponentIn ((actStd _ _ _ _ hr pos).stabilizerSet x) (ratPt 1) →
    g ^ (p ^ u) = 1
  containment (le : 1 ≤ (u : ℕ∞)) :
    connectedComponentIn ((actStd _ _ _ _ hr pos).stabilizerSet x) (ratPt 1) ⊆
      ptMap (jetPerf.lower le) ⁻¹' {ratPt 1}
  locallyClosed : IsLocallyClosed ((actStd _ _ _ _ hr pos).orbitSet x)
  dimension {b q} : Represents x b → HasSlopes σ b⁻¹ q →
    ∃ m : ℕ, gap q = m ∧
      dimSet ((actStd _ _ _ _ hr pos).orbitSet x) = ↑(jetDim n E l) + m
  finite_residue (le : 1 ≤ (u : ℕ∞)) :
    (ptMap (jetPerf.lower le) '' (actStd _ _ _ _ hr pos).stabilizerSet x).Finite

variable (p σ w)

/-- Orbit theorem. -/
structure OrbitTheorem : Prop extends Arithmetic p n σ where
  uniform : ∃ l₀ D, ∀ l ≥ l₀, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
    Crystalline p k σ w l D ∧ Low p k σ w l ∧
      ∀ (u : ℕ) (hr : Room w l u) (pos : 0 < (u : ℕ∞))
        (x : (std p k σ w l).BasePts), OnOrbit hr pos x

variable (k)

/-- Space of paths starting at the standard lattice. -/
abbrev paths := pb (chain.src p k w) (latSpace.stdHom ..)

structure DimensionCounts : Prop where
  actor (l : ℕ) (hl : 0 < l) :
    dim (jetPerf p k n E l) = jetDim n E l
  path : dim (paths p k w) = (w.map Step.dim).sum
  atlas (l : ℕ) (hl : 0 < l) :
    dim (std p k σ w l) = ↑(w.map Step.dim).sum + jetDim n E l
  truncation (l m : ℕ) (hl : 0 < l) (h : (l : ℕ∞) ≤ m)
      (S : Set (std p k σ w l).Pt) (hc : IsLocallyClosed S) :
    dimSet (ptMap (lowerStd h) ⁻¹' S) + jetDim n E l = dimSet S + jetDim n E m

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications
