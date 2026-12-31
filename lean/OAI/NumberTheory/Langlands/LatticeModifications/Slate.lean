module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Shops
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
## A contact bill of fare

Raw data side of the roast in the contact insertion lemma.
Temperatures (including tips) are in physical units.
`Bank.top` is **pre** markup. `add` is the markup itself,
which may be positive or negative.

`Frost` says the chamber heights used for earning can be approximated
by the offers on string pairs with labels, the latter taken from
nearby poses and using residual strings agreeing with them. This will
transfer prices of raw offers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Bank (K : Type*) where
  top : ℝ
  tip : K → Tip ℝ

variable {K : Type*}

def Bank.Active (v : Bank K) : Prop :=
  ∃ i, ¬ (v.tip i).Flat

def Bank.share (v : Bank K) (add : ℝ) (k : K) :=
  v.top + add - (v.tip k).apex

abbrev Slate (L : Patch l) (K : Type*) :=
  (Bool → l.RootDay L.q.shape) → (Bool → AutoSpace S.n F) → Bank K


variable {L : Patch l} {I : Type*} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges} {d δ : ℝ}
  (a : L.Around d δ r A)

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around.bay (a : L.Around d δ r A) (z : Bool) : A.slots :=
  ⟨L.slot z, a.slots.symm ▸ L.slot_mem z⟩

def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around.bayCast (z : Bool) (x : l.RootDay L.q.shape) : l.RootDay (y (a.bay z)) :=
  cast (congrArg l.RootDay (a.shape _ (L.slot_mem z)).symm) x


variable {U : UFrame I}

/-- Approximation on every active chamber. -/
def Frost (a : L.Around d δ r A) (t : ℝ) (s : Point.Roast (U.Sky (r.poses A)) K)
    (B : Slate L K) (add : ℝ) : Prop :=
  ∀ x ∈ s.hall, ∀ ε > (0 : ℝ), ∀ k, ∀ᶠ z in x.f,
    ∃ y, (∀ i, Synch t (a.bayCast i (y i)) ((z.2.pair (a.bay i)).string false)) ∧
      let v := B y (fun i => z.2.label (a.bay i))
      v.Active ∧
        (¬ (s.tip k x).Flat → ¬ (v.tip k).Flat) ∧
        s.top x ≤ v.top + add + ε ∧
        |s.share k x - v.share add k| ≤ ε


variable {V W : Type*} [Lattice V] [Ranked V] [Lowers V] [OrderBot V]
    [Lattice W] [Ranked W] [Lowers W]

/-- Guarantee about an auction assembled from geometric data.
Conditional on earning prices; see `Print.guarantee`.
All prices (including κ) in physical units. -/
def Artifact (a : L.Around d δ r A)
    (P : Surface (U.Sky (r.poses A)) V)
    (Q : Surface (U.Sky (r.poses A)) W)
    (B : Slate L K)
    (t add step κ H fee : ℝ) : Prop :=
  ∃ s : Point.Roast (U.Sky (r.poses A)) K,
    s.hall ⊆ r.Home U A ∧
    Frost a t s B add ∧
    ((∀ x ∈ s.hall, s.top x ≤ H) →
      s.Good H ∧
      (P.Rich s.hall →
        (∀ k, s.Earns P Q k step κ H) →
        fee ≤ clip (P.env s.hall s.top) ⊥ (raise step κ)))

end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
