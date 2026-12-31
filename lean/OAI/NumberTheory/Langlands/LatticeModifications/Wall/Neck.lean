module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Paint

/-!
# The neck of a loom

Wraps the geometric services needed to run an engine. The terminal
control and amplification are uniform in the ordnance; the polished
model can be prepared on the starting layer itself.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Ordnance Filter

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
variable {M : Model O T} {B I : Type}

structure Neck (M : Model O T) (B I : Type) extends Bean M.farm.Skin B I where
  length : ℕ
  coast : Fin length → S.Coast
  boost : ℝ

namespace Neck
structure Valid [LinearOrder I] (w : Neck M B I)
    (l : Lace M.farm.special.gd B I) (W : Founts S) : Prop where
  inspects : w.toBean.Inspects l
  dim : w.F.r = S.dim
  apart : Pairwise (fun i j => (w.coast i).Apart (w.coast j))
  pos : 0 < w.boost
  speaker {A : Ordnance S} {a} {p : A.Birch} : p.Source a W →
    ∀ᶠ X in atTop, ∃ ping : Fin w.length → X.Notes,
      (∀ i, p.tells X (ping i) (A.beacon (w.coast i))) ∧
      ∀ (f : X.M.Map M) (unit : f.layer.e = 1),
        ∀ t, w.F.dim t = 0 → ∀ y : X.Fingers,
          ∃ i, w.reach (f.probe unit y) t ≤ w.boost * y.eval (ping i)

end Neck
class NeckAPI (S : Shape R) : Prop where
  plain (l : ℕ) : (Layer.plain S l).Valid
  weave {O : Layer S} {T : Trait S} {M : Model O T} {N} {W : Founts S} :
    W.Valid → M.Nice → M.Loose N → 0 < O.level → M.farm.Day S.dim →
    ∀ {B I : Type} [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
      {l : Lace M.farm.special.gd B I}, l.Valid →
      ∃ w : Neck M B I, w.Valid l W ∧
        ∃ Z : Model O T, Z.Nice ∧ Z.Loose N ∧
          ∃ (f : Z.Map M) (u : f.layer.e = 1),
            f.layer = .refl O ∧ Z.act.Equivariant M.act f.map ∧
            Farm.Paint w.toBean (f.probe u) (fun b => f.coat (l.horiz b))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
