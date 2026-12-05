module
public import OAI.Yamabe.Monopole.TorusWeights

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.Monopole
namespace TorusAngles

open Classical in
/-- Factors where the holonomy represented by `t` has an enlarged centralizer. -/
def roots (t : TorusAngles) : Finset (Fin 3) :=
  Finset.univ.filter fun i => ∃ n : ℤ, 2 * t i.castSucc = n

theorem mem_roots {t : TorusAngles} {i : Fin 3} :
    i ∈ t.roots ↔ ∃ n : ℤ, 2 * t i.castSucc = n := by
  simp [roots]

open Classical in
/-- Matter weights that are parallel for holonomy `t`. -/
def res (t : TorusAngles) : Finset Weight :=
  Finset.univ.filter fun w => ∃ n : ℤ, w.eval t = n

theorem mem_res {t : TorusAngles} {w : Weight} :
    w ∈ t.res ↔ ∃ n : ℤ, w.eval t = n := by
  simp [res]

/-- Angles in the standard closed alcove. No condition in circle factor. -/
def Dominant (t : TorusAngles) : Prop :=
  ∀ i : Fin 3, t i.castSucc ∈ Set.Icc 0 (1 / 2)

end TorusAngles
end Yamabe.Monopole

end

end

end OAI
