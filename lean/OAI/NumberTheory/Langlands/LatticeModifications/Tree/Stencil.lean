module

public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Stencils: factoring on each edge

A stencil specifies a family of local constraints on a row of maps
out of a single wire. Used in P4 `trees:quotient`: one constraint
per edge per choice of the masks on the rest of the tree; require that
the family on that line factor through a prescribed row (the edge
quotient row tensored with the remaining ordinary wires).

We need the universal property in a strong form, stable under
external amplification or other changes of coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open scoped Ac

variable {V W : Ac.{0}} {A B C : V} {M N : Type}

/-- The row jointly generates, i.e. is jointly epimorphic. -/
def Generates (r : M → Mor A B) : Prop :=
  ∀ ⦃C : V⦄ ⦃f g : Mor B C⦄, (∀ m, r m ≫ₐ f = r m ≫ₐ g) → f = g

/-- The second row factors through the first. -/
def Factors (r : M → Mor A B) (u : M → Mor A C) : Prop :=
  ∃ f : Mor B C, ∀ m, u m = r m ≫ₐ f

/-- A line in mask space and a row on that line. -/
structure Line (A : V) (M : Type) where
  I : Type
  index : I → M
  target : V
  row : I → Mor A target

/-- Edge-factorization constraints on rows with domain A indexed by M. -/
structure Stencil (A : V) (M : Type) where
  L : Type
  line : L → Line A M

/-- Maps of measured abelian categories considered in `Stencil.Presents`. -/
structure Passive [Abel V] [Abel W] [Measured V] [Measured W] (F : AF V W) : Prop where
  exact : F.Exact
  cost : ∃ c : ℝ, 0 < c ∧ ∀ X, len W (F X) ≤ c * len V X

namespace Stencil

/-- Move along a functor. -/
def map (s : Stencil A M) (F : AF V W) : Stencil (F A) M where
  L := s.L
  line l :=
    let k := s.line l
    ⟨k.I, k.index, F k.target, fun i => F.map (k.row i)⟩

/-- Move along a change of domain. -/
def pre (s : Stencil A M) (f : Mor C A) : Stencil C M where
  L := s.L
  line l :=
    let k := s.line l
    ⟨k.I, k.index, k.target, fun i => f ≫ₐ k.row i⟩

/-- The row obeys the constraints. -/
def Respects (s : Stencil A M) (u : M → Mor A B) : Prop :=
  ∀ l, Factors (s.line l).row (u ∘ (s.line l).index)

/-- The row is universal among rows obeying the constraints.
In detail: it generates; and composition with the row realizes
exactly those families factoring through the prescribed rows on
every line. -/
structure Universal (s : Stencil A M) (r : M → Mor A B) : Prop where
  generates : Generates r
  factors {C : V} (u : M → Mor A C) : Factors r u ↔ s.Respects u

/-- Universal also after bounded exact change to any length-complete
measured abelian category. -/
def Presents [Abel V] [Measured V] (s : Stencil A M) (r : M → Mor A B) : Prop :=
  ∀ ⦃W : Ac.{0}⦄ [Abel W] [Measured W] [LengthComplete W] (F : AF V W), Passive F →
    (s.map F).Universal (fun m => F.map (r m))

/-- The empty stencil. -/
def empty : Stencil A M := ⟨Empty, Empty.elim⟩

/-- Add one edge. -/
def attach (s : Stencil A M) (g : N → Mor A B) : Stencil A (M × N) where
  L := (s.L × N) ⊕ M
  line
    | .inl (l,n) =>
      let k := s.line l
      ⟨k.I, fun i => (k.index i, n), k.target, k.row⟩
    | .inr m => ⟨N, fun n => (m,n), B, g⟩

end Stencil

variable [Abel V] [Measured V] [Abel W] [Measured W]

lemma Passive.id : Passive (AF.id V) :=
  ⟨(fun _ _ _ _ _ h => h), 1, one_pos, fun X =>
    (one_mul (len V X)).ge⟩

lemma Passive.seq {U : Ac.{0}} [Abel U] [Measured U] {F : AF V W} {G : AF W U}
    (hF : Passive F) (hG : Passive G) : Passive (F.seq G) := by
  obtain ⟨b, bp, hb⟩ := hF.cost
  obtain ⟨d, dp, hd⟩ := hG.cost
  refine ⟨(fun _ _ _ _ _ h => hG.exact (hF.exact h)), d*b, mul_pos dp bp, fun X => ?_⟩
  rw [mul_assoc]
  exact (hd (F X)).trans (mul_le_mul_of_nonneg_left (hb X) dp.le)

lemma Stencil.Presents.universal [LengthComplete V] {s : Stencil A M} {r : M → Mor A B}
    (h : s.Presents r) : s.Universal r :=
  h (AF.id _) Passive.id

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
