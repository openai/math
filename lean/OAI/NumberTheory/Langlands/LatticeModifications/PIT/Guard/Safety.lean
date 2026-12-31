module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

/-!
# Guard laws

Closure of component guards. For rank arguments, need safe auxiliary
isomorphisms. Require the family version (to or from a direct sum);
thus don't assume arbitrary biproduct inclusions are safe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Guard

variable {I : Type} {M : Machine I} (G : Guard M) (i : I)

/-- Safety at gear zero. -/
def Safe {X Y} (f : (M.bench i).Arr X Y) :=
  G.accepts i (Car.pure _ _ f)

/-- Safety of a passive coherence. -/
def Clear {X Y : M.N i} (f : IsoA X Y) :=
  G.Safe i ((M.bench i).F.map f.hom) ∧ G.Safe i ((M.bench i).F.map f.inv)

structure Coherent : Prop where
  id (X) : G.Safe i (X := X) (aid _)
  assoc (X Y Z) : G.Clear i (tAssoc X Y Z)
  left (X) : G.Clear i (tLUnit X)
  right (X) : G.Clear i (tRUnit X)
  braid (X Y) : G.Clear i (tBraid X Y)
  zero (g X Y) : G.accepts i (g := g) (X := X) (Y := Y) 0
  add {g X Y a b} : G.accepts i (g := g) (X := X) (Y := Y) a →
    G.accepts i b → G.accepts i (a+b)
  smul {g X Y a} : G.accepts i (g := g) (X := X) (Y := Y) a →
    ∀ c : ℚ, G.accepts i (c • a)
  seq {g h k X Y Z a b} :
    G.accepts i (g := g) (X := X) (Y := Y) a →
    G.accepts i (g := h) (X := Y) (Y := Z) b →
    ∀ e : g+h=k, G.accepts i (a.thenTo b e)
  whisk {g X Y a} : G.accepts i (g := g) (X := X) (Y := Y) a →
    ∀ Z, G.accepts i (a.whiskL Z)

open Classical in
/-- Existence of safe rank assemblies in any bank. -/
def SafeRank :=
  ∀ (J : Type) [Fintype J] (A : J → M.N i) (B : M.N i),
    (M.bench i).rank B = ∑ j, (M.bench i).rank (A j) →
    ∀ r, (M.bench i).S.Bank r →
      ∃ (u : ∀ j, (M.bench i).Arr (A j) B) (v : ∀ j, (M.bench i).Arr B (A j)),
        (∀ j, G.Safe i (u j) ∧ (M.bench i).s.Supports r (u j)) ∧
        (∀ j, G.Safe i (v j) ∧ (M.bench i).s.Supports r (v j)) ∧
        (∀ j, u j ≫ₐ v j = aid _) ∧ (∀ j k, j ≠ k → u j ≫ₐ v k = 0) ∧
        (∑ j, v j ≫ₐ u j) = aid _

end Guard

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
