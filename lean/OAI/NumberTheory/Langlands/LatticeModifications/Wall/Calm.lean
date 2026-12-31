module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang

/-!
# Remarks at integral returns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open CategoryTheory _root_.OAI.NumberTheory.Langlands.Witt AG

variable {R : Roster} {S : Shape R} {A : R.Alg}

namespace Ground

lemma badge_familiar (G : Ground) (j : G.J) :
    G.ratConst G.home j = j.val := by
  exact G.ratMap_id (A := G.home) _

end Ground

namespace Badge

lemma familiar (b c : Badge S R.home) (h : b.data = c.data) :
    ∃ j : R.JAll, j • b = c := by
  let g i := c.g i * (b.g i)⁻¹
  have fixed i : R.ratF R.home (g i) = g i := by
    dsimp only [g]
    rw [map_mul,map_inv]
    conv_rhs =>
      rw [show c.g i = _ from c.mark i, show b.g i = _ from b.mark i,
        h,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  let j : R.JAll := fun i => ⟨g i,fixed i⟩
  refine ⟨j, Badge.ext h (funext fun i => ?_)⟩
  rw [smul_g, Ground.badge_familiar]
  exact inv_mul_cancel_right _ _

end Badge


namespace Shape

def Calm (x : S.atlas ⊤ A) : Prop := ∀ i, S.trip x i ∈ Gauge.laurent.range

variable [IntegralLang R.p R.n R.E]

lemma Calm.lift {x : S.atlas ⊤ R.home} (h : Calm x) :
    ∃ b : Badge S R.home, b.data = x ∧ b.White := by
  choose g hg using fun i => IntegralLang.solve (K := R.k) R.σ
    (b := S.trip x i) (Gauge.bounded_zero_iff.mpr (h i))
  exact ⟨⟨x,g,fun i => (hg i).2⟩,rfl,fun i => Gauge.bounded_zero_iff.mp (hg i).1⟩

lemma Calm.white (b : Badge S R.home) (h : Calm b.data) :
    ∃ j : R.JAll, (j • b).White := by
  obtain ⟨c,hc,white⟩ := h.lift
  obtain ⟨j,rfl⟩ := Badge.familiar b c hc.symm
  exact ⟨j,white⟩

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
