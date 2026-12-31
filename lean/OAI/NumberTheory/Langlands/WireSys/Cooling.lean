module

public import OAI.NumberTheory.Langlands.WireSys.Tariff
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Image

/-!
# Cooling

Return property used in the continuation proof. An attained subuniverse
of a rank ultrapower containing everything tight can be embedded into
an extension where a clear subsystem has splitting; membership in that
subsystem detects asymptotic clearness. And we can arrange reflection
of splitting on a specified constant cocycle.

In arithmetic the extension will be a pullback of the ambient system,
the ultrapower subuniverse coming from the trimmed ultrapower on constant
wires, and embedding by EC return.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open Filter
open scoped Ac

variable {C : Ac} [Tensor C] {M : WireSys C}

structure Cooling (P : M.Tariff) (U : UFrame ℕ) where
  A : WireSys C
  Q : UL U (fun _ ↦ M) A
  V : A.Sub
  [indep : A.Independent]
  [attained : A.Attained]
  [attainedV : V.sys.Attained]
  tight {X} (x : ℕ → M.pred X) (h : P.Tight U.f x) : V.mem (Q.cls x)
  B : WireSys C
  [indepB : B.Independent]
  [attainedB : B.Attained]
  g : V.sys.Emb B
  W : B.Sub
  [completeW : W.sys.Complete]
  free_test {X} (x : ℕ → M.pred X) (y : V.sys.pred X) (h : Q.cls x = V.incl y) :
    P.Free U.f x ↔ W.mem (g y)
  split : W.sys.AllSplit

namespace Cooling

attribute [instance] indep attained attainedV indepB attainedB completeW

variable {P : M.Tariff} {U : UFrame ℕ} (K : Cooling P U)

def diag : M.Emb K.V.sys :=
  K.V.lift K.Q.diag (fun x ↦ K.tight _ (P.tight_const U.f x))

theorem incl_diag : K.V.incl.comp K.diag = K.Q.diag := by ext; rfl

end Cooling

def Tariff.CanCool (P : M.Tariff) : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {X : C} (p : M.Label (X ⊗ₒ X) G)
    (U : UFrame ℕ), U.f ≤ atTop →
    ∃ K : Cooling P U, K.B.CanSplit X ((K.g.comp K.diag).label p) → M.CanSplit X p

end OAI.NumberTheory.Langlands.WireSys
