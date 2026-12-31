module
public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-!
# Comparing rows in high positive regions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- A row in the heart of an enhanced coefficient category, coming from assembly.
Formulation via a mint to allow measurements in smaller coefficients. -/
def Rich (Ω : M) (L : Metal) (r : Row M L.C.Obj) : Prop :=
  ∃ (H : Heart) (k : AF H.C L.heart) (c : ℝ) (q : Row M H.C),
    (Mint.mk L k).Good c ∧ LengthComplete H.C ∧ q.Assembled Ω ∧ Nonempty (q.map (Mint.up ⟨L,k⟩) ≅ r)

/-- Observations of a category in enhanced coefficients. -/
structure Scanner (D : DGCat.{0}) where
  L : Metal
  Pt : Type
  read : Pt → D.Obj ⥤ L.C.Obj
  high : Filter Pt

namespace Scanner

variable {D : DGCat.{0}} (s : Scanner D)

/-- At high points the observation is in the heart. -/
def Warm (X : D.Obj) : Prop := ∀ᶠ t in s.high, s.L.price.Icc 0 0 ((s.read t).obj X)

/-- At high points the row is in the heart and assembled. -/
def Fat (Ω : M) (r : Row M D.Obj) : Prop :=
  ∀ᶠ t in s.high, Rich Ω s.L (r.map (s.read t))


structure Good : Prop where
  metal : s.L.Good
  iso {X Y : D.Obj} (f : X ⟶ Y) : (∀ᶠ t in s.high, IsIso ((s.read t).map f)) → IsIso f
  noNeg {X Y} : s.Warm X → s.Warm Y → D.NoNeg X Y
  faithful {X Y} : s.Warm X → s.Warm Y →
    ∀ f g : X ⟶ Y, (∀ᶠ t in s.high, (s.read t).map f = (s.read t).map g) → f = g
  extend {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {r q : Row M D.Obj}
    (f : r.src ⟶ q.src) (hr : s.Fat Ω r) (hq : s.Warm q.tgt)
    (h : ∀ᶠ t in s.high, (r.map (s.read t)).Pass (q.map (s.read t)) ((s.read t).map f)) :
    ∃! g : r ⟶ q, g.src = f

variable {ι : Type} {d : ι → ℕ}

/-- Read vertices after a probe functor. -/
abbrev scan (L : Metal) (j : D ⟶ Probe.cat ℚ d L.C) : Scanner D where
  L := L
  Pt := ι → ℚ
  read t := j.h ⋙ Probe.eval ℚ d L.C t
  high := atTop

end Scanner

class ScannerLaw : Prop where
  good [Probe.PricingAPI] {ι : Type} [Fintype ι] {d : ι → ℕ}
    {D : DGCat.{0}} [Stable D] {L : Metal} {j : D ⟶ Probe.cat ℚ d L.C}
    (m : L.Good) (h : ∀ z ∈ Probe.upper, ∃ P r, Price.DirectComplete P ∧
      j.Shows P (Probe.price d ⟨_, m.complete⟩ z) r) :
    (Scanner.scan L j).Good

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
