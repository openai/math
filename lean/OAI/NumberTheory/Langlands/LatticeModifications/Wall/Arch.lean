module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose

/-!
# Arch that tolerates varying tags

For pulling models using a roof, a subtlety is compatibility with changing
actors in the perturbed parameters. We impose an existence condition,
tested on local domains (e.g. DVR-like points), with a specified residual
actor. Perturbations are allowed to change across the comparison: in
particular, no natural transformations of error coordinates are needed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}

namespace Arch

open Shape Filter

variable {M : Model O T} {src : U ⟶ M.space} (P : Arch M O' T' src)
  {N : Precision S} {m : ℕ}

/-- Pointwise arch condition at fixed error parameters. `f` can be taken to
be reduction to a residue field. It tests compatibility of residual actors.
-/
def Tests (s : M.Slack N m) (N' : Precision S') (n : ℕ) : Prop :=
  ∀ {A B : R.Alg} [IsLocalRing A] [IsDomain A] (_ : IsField B)
    (u v : U A)
    (_ : M.param.val (src.app u) ≠ 0)
    (f : A ⟶ B) (_ : IsLocalHom f.hom)
    (_ : R.line.map f (M.flexBase.app (src.app u)) = (0 : R.Coord B))
    (e : S.inputs A) (a : S.Actor O.level A) (h)
    (_ : s.lift (src.app u) e a h = src.app v),
  ∃ (e' : S'.inputs A) (a' : S'.Actor O'.level A)
    (h' : a'.Fits (T'.nudge N' n (O'.t.app (P.tgt.app u)) e')),
  O'.lift _ a' (P.tgt.app u) h' (T'.allowed_nudge _ _ _ _) = P.tgt.app v ∧
  ∀ b : (M.gd.restrict src).arr B,
    b.left = U.map f u → b.right = U.map f v → b.val.actor = Actor.map f a →
      (P.map.arr.app b).actor = Actor.map f a'

/-- Arch condition for precision pair. -/
def Holds (N : Precision S) (N' : Precision S') : Prop :=
  ∀ n, ∀ᶠ m in atTop, ∃ s : M.Slack N m, P.Tests s N' n

end Arch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
