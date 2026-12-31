module

public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Attainment over pullbacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace EmbOver
variable {C D : Ac} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D} {F : TFun C D}
variable (f : S.EmbOver F T) {X Y Z : C}

@[simp] theorem replicaDist_pair (p : S.pred (X ⊗ₒ Y)) (q : S.pred (X ⊗ₒ Z)) :
    T.replicaDist (f.pair X Y p) (f.pair X Z q) = S.replicaDist p q := by
  rw [replicaDist, replicaDist, ← triple_cyl12, ← triple_cyl13, dist_eq_rdist,
    RankHom.rdist_apply, triple_scale, one_mul]; rfl

@[simp] theorem dist_pair (p q : S.pred (X ⊗ₒ Y)) :
    dist (f.pair X Y p) (f.pair X Y q) = dist p q := by
  rw [dist_eq_rdist, RankHom.rdist_apply, pair_scale, one_mul]; rfl

end EmbOver

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] (T : WireSys D) (F : TFun C D)

instance [T.Attained] : (T.pull F).Attained where
  descend {X Y} h p := by
    rw [mass_pull] at h
    let f := T.pullEmb F
    obtain ⟨x, hx⟩ := T.descend h (f.pair X Y p)
    refine ⟨x, ?_⟩
    rw [mass_pull, ← f.dist_pair, ← f.replicaDist_pair p p, f.pair_cyl]
    exact hx

end OAI.NumberTheory.Langlands.WireSys
