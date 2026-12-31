module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixFrob

/-!
# Localization target

`Corr` covers bivariant operations relative to the
input lattice (with a chain orientation shift for the source).
The finite-span condition recovers uncompleted equivariant Chow groups.
State `cyc:loc` directly with denominators cleared in that group.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {u v : List (Step n E)}
  [ChowBM k] [Biv (Space k)] [Orientation k]

def _root_.OAI.NumberTheory.Langlands.AG.Op.finiteSpan {C : Type 1} [Category.{1} C]
    [BM C] [Biv C] {X Y : C} (f : X ⟶ Y) : Submodule ℚ (Op f) :=
  Submodule.span ℚ {α | ∃ i, α.HasDegree i}

open Step Corr
namespace Fix

variable (p k n E) in
def charMap : Coord n E ℚ →ₐ[ℚ] A (torus p k n E) :=
  MvPolynomial.aeval fun (e,i) => chern (weightLine p k e i) 1

variable {Y : Space k} {g : Y ⟶ torus p k n E} {I : Type} [Fintype I]

/-- Equality to a sum in localized equivariant Chow. -/
def HasExpansion (x : Op g) (y : I → Op g) (c : I → Frac n E ℚ) : Prop :=
  ∃ d : Coord n E ℚ, d ≠ 0 ∧ ∃ z : I → Coord n E ℚ,
    (∀ i, algebraMap _ _ d * c i = algebraMap _ _ (z i)) ∧
    Op.scale (charMap p k n E d) x = ∑ i, Op.scale (charMap p k n E (z i)) (y i)

variable (p k)
/-- Section of the torus-extension chain. -/
def site (a : Idxs u) :
    torus p k n E ⟶ pb (chain.src p k u) (input ..) :=
  pb.lift (fixedChain p k a) (𝟙 _) (fixedChain_src ..)


def Matches (u v : List (Step n E)) : Type :=
  {ab : Idxs u × Idxs v // ab.1.wt = ab.2.wt}

instance : Fintype (Matches u v) := by classical unfold Matches; infer_instance

variable (u v) in
abbrev theater :=
  pb.snd (pair.fst p k u v ≫ chain.src ..) (input ..)

def duo (i : Matches u v) :
    torus p k n E ⟶ pb (pair.fst p k u v ≫ chain.src ..) (input ..) :=
  pb.lift (pair.lift (fixedChain p k i.val.1) (fixedChain p k i.val.2)
    (by rw [fixedChain_src, fixedChain_src])
    (by rw [fixedChain_tgt, fixedChain_tgt, i.property]))
    (𝟙 _) (by rw [← Category.assoc, pair.lift_fst, fixedChain_src]; rfl)

def fixedPair (i : Matches u v) : Op (theater p k u v) :=
  Op.point (duo p k i) rfl

variable {p k} [ChainOrientation p k n E] [CorrMatrix p k n E]

def restrict (α : Corr p k u v) : Op (theater p k u v) :=
  (rel α).base (pb.isPullback ..)

variable (p k n E)

structure LocalizationTheorem : Prop where
  ring : Set.BijOn (charMap p k n E) Set.univ {a | a ∈ Op.finiteSpan (𝟙 (torus p k n E))}
  euler {u : List (Step n E)} (a : Idxs u) :
    Op.stalk ((chain.orient p k u).base (pb.isPullback ..))
      (site p k a) (Op.point (site p k a) rfl) =
      total (fun e i => chern (weightLine p k e i) 1) a

  basis {u v : List (Step n E)} {x : Op (theater p k u v)}
      (hx : x ∈ Op.finiteSpan _) : ∃! c, HasExpansion x (fixedPair p k) c
  expansion {u v : List (Step n E)} (α : Corr p k u v)
      (ha : α ∈ Op.finiteSpan _) :
    HasExpansion (restrict α) (fixedPair p k)
      (fun i => loc α i.val.2 i.val.1 / total (z ℚ) i.val.2)
  restrict_finite {u v : List (Step n E)} (α : Corr p k u v)
      (ha : α ∈ Op.finiteSpan _) : restrict α ∈ Op.finiteSpan _
  zeros {u v : List (Step n E)} (α : Corr p k u v)
      (ha : α ∈ Op.finiteSpan _) (a : Idxs u) (b : Idxs v)
      (hne : a.wt ≠ b.wt) : loc α b a = 0
  injective {u v : List (Step n E)} :
    Set.InjOn loc (Op.finiteSpan (pair.fst p k u v) : Set (Corr p k u v))
  composition {u v w : List (Step n E)} {α : Corr p k u v} {β : Corr p k v w}
      (ha : α ∈ Op.finiteSpan _) (hb : β ∈ Op.finiteSpan _) :
    loc (thenCorr α β) = loc β * loc α
  concatenation {r s u v : List (Step n E)} {α : Corr p k r s} {β : Corr p k u v}
      (ha : α ∈ Op.finiteSpan _) (hb : β ∈ Op.finiteSpan _)
      (a : Idxs r) (b : Idxs s) (c : Idxs u) (d : Idxs v) :
    loc (tensor α β) (Idxs.join _ _ (b,d)) (Idxs.join _ _ (a,c)) =
      loc α b a * loc β d c

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
