module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Setup
public import OAI.NumberTheory.Langlands.AG.GrassBasic

/-!
# Optional moduli bridge for the orbit theorem

The orbit statement is already accompanied by a dictionary. The extra
statement here gives a direct Lean theorem specifically on the moduli
meaning of its terms. It's intended as an aid to verifying that they do
indeed apply to the moduli in the manuscript. For this route we can take
the names of the spaces, maps and even `Represents` as black boxes and
understand them just through their properties; no need to learn how the
proof handles lattices / frames / etc. internally.

Here the concrete models are literally chains in Laurent-Witt columns,
with endpoint frames as bases after reducing mod the level, and we give
the identification with these (including all lift choices).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {w : List (Step n E)}

variable (p) in
/-- Lattices for the chain, indexed also beyond its end for convenience. -/
@[ext] structure Chains (w : List (Step n E)) (A : Type) [CommRing A] where
  L : ℕ → E → Submodule (WittVector p A) (Fin n → Laurent p A)
  finiteProjective i e : FiniteProjective (WittVector p A) (L i e)
  spans i e (v : Fin n → Laurent p A) :
    ∃ m : ℕ, (p : WittVector p A) ^ m • v ∈ L i e
  start e v : v ∈ L 0 e ↔ ∀ j, ∃ z, Laurent.of z = v j
  edge (i : ℕ) (h : i < w.length) :
    Step.Rel (IsModification (p : WittVector p A) WittVector.constantCoeff) w[i] (L i) (L (i+1))
  tail (i : ℕ) : w.length ≤ i → L i = L w.length

variable {A : Type} [CommRing A]

/-- A basis per factor over truncated Witt, i.e., of reduction. -/
abbrev Bases (l : ℕ) (c : Chains p w A) :=
  ∀ e : E, Module.Basis (Fin n) (JetRing p l A)
    (Change (JetRing.of (p := p) (R := A) (l := l)) (c.L w.length e))

/-- Matrix entries in columns lifting the basis elements. -/
def Lift {l : ℕ} {c : Chains p w A} (β : Bases l c) (X : MatFamily n E (Laurent p A)) : Prop :=
  ∀ e j, ∃ v : c.L w.length e, v.val = (fun i => X e i j) ∧
    toChange (JetRing.of (p := p) (R := A) (l := l)) _ v = β e j

variable (p) (k : Type) [Field k] [CharP k p] [IsAlgClosed k] [Finite E]
    (σ : Equiv.Perm E)

structure Bridge where
  /-- The unframed paths identify with our concrete chains. -/
  path (w : List (Step n E)) {A : CommAlgCat.{0} k} [PerfectRing A p] :
    paths p k w A ≃ Chains p w A
  /-- Base change tensors each lattice, with columns transformed entrywise. -/
  change_path (w : List (Step n E)) {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (y : paths p k w A) (i e) :
    ∃ f : (path w y).L i e →ₛₗ[WittVector.map (p := p) φ.hom.toRingHom]
        (path w ((paths ..).map φ y)).L i e,
      IsBC f ∧ ∀ v j, (f v).val j = Laurent.map φ.hom.toRingHom (v.val j)
  /-- Successive perfected Grassmannians, over a point. -/
  empty : Nonempty (paths p k ([] : List (Step n E)) ≅ Space.pt k)
  extend (w : List (Step n E)) (s : Step n E) :
    ∃ M : QC (paths p k w), M.HasRank n ∧
      ∃ u : paths p k (w ++ [s]) ≅
          (Grass M (if s.down then s.rank else n - s.rank)).perfection p,
        -- projection just forgets the last step
        ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (y : paths p k (w ++ [s]) A)
          (i : ℕ), i ≤ w.length →
          (path w ((u.hom ≫ perfection.proj .. ≫ Grass.π ..).app y)).L i =
            (path _ y).L i

  /-- Atlas points identify with concrete chains + bases, over paths. -/
  frame (w : List (Step n E)) (l : ℕ) (hl : 0 < l) {A : CommAlgCat.{0} k} [PerfectRing A p] :
    std p k σ w l A ≃ (Σ c : Chains p w A, Bases l c)
  over (w : List (Step n E)) (l : ℕ) (hl : 0 < l) {A : CommAlgCat.{0} k} [PerfectRing A p]
      (x : std p k σ w l A) :
    (frame w l hl x).1 = path w ((trail ..).app x)
  /-- All possible lifts of the chosen bases are precisely the matrices of representatives. -/
  lift (w : List (Step n E)) (l : ℕ) (hl : 0 < l) {A : CommAlgCat.{0} k} [PerfectRing A p]
      (x : std p k σ w l A) (X : MatFamily n E (Laurent p A)) :
    Lift (frame w l hl x).2 X ↔ ∃ b, Represents x b ∧ matrix b = X
  /-- A representative sends the standard lattice onto the endpoint. -/
  spans (w : List (Step n E)) (l : ℕ) (hl : 0 < l) {A : CommAlgCat.{0} k} [PerfectRing A p]
      (x : std p k σ w l A) (b) :
    Represents x b → ∀ e v, v ∈ (frame w l hl x).1.L w.length e ↔
      ∃ z : Fin n → WittVector p A, (matrix b e).mulVec (fun j => Laurent.of (z j)) = v
  /-- Base change of frames on any representative. -/
  change_frame (w : List (Step n E)) (l : ℕ) (hl : 0 < l) {A B : CommAlgCat.{0} k}
      [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : std p k σ w l A) (b) :
    Represents x b →
      Represents ((std ..).map φ x) (Gauge.map (Laurent.map φ.hom.toRingHom) b)
  /-- Lower is over paths (and identified on frames by Columns.lower). -/
  trail_lower (w : List (Step n E)) (l u : ℕ) (h : (l : ℕ∞) ≤ u) :
    lowerStd h ≫ trail p k σ w l = trail p k σ w u
  /-- Action by a change of basis. -/
  motion (w : List (Step n E)) (l : ℕ) (hl : 0 < l)
      (u : ℕ) (hr : Room w l u) (pos : 0 < (u : ℕ∞))
      {A : CommAlgCat.{0} k} [PerfectRing A p] (a : Gauge n E (WittVector p A))
      (x : std p k σ w l A) :
    let y := (actStd p k σ w hr pos).act (jetPerf.trunc u a) x
    let g := Gauge.F σ (laurent a)
    (∀ b, Represents x b → Represents y (g * b * (laurent a)⁻¹)) ∧
      ∀ i e v, (matrix g e).mulVec v ∈ (frame w l hl y).1.L i e ↔
        v ∈ (frame w l hl x).1.L i e

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
