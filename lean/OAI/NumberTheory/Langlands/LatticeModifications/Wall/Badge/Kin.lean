module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Ratio

/-!
# On a perfect domain, two badges on the same data are related by a common remarking; cf. `../Ridge`
over the ground field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Badge

open CategoryTheory

variable {R : Roster} {S : Shape R} {A : R.Alg}
  [PerfectRing A R.p] [IsDomain A]

lemma lamp_kin {B C : Badge S A} (h : B.data = C.data) :
    ∃ j : R.JAll, j • B = C := by
  have fix (i) : R.ratF _ (C.g i * (B.g i)⁻¹) = C.g i * (B.g i)⁻¹ := by
    rw [map_mul,map_inv]
    symm
    nth_rw 1 [show C.g i = _ from C.mark i]
    nth_rw 1 [show B.g i = _ from B.mark i]
    rw [h]; group
  choose j hj using show ∀ i, ∃ j, R.ratConst A j = C.g i * (B.g i)⁻¹ from by
    intro i
    obtain ⟨u,_,hu⟩ := R.ratio_exists (fix i)
    exact ⟨_,(hu (𝟙 A)).symm.trans (R.ratMap_id _)⟩
  refine ⟨j,Badge.ext h (funext fun i => ?_)⟩
  rw [smul_g,hj,inv_mul_cancel_right]

end Badge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
