module

public import OAI.NumberTheory.Langlands.RankEmb
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Rank-preserving embeddings give rank homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankPP.Emb


variable {C : Ac} {S T : RankPP C} (f : S.Emb T) {X : C}

@[simp] theorem rk_app (p : S.pred X) : rk (f p) = rk p := f.len_app p

@[simp] theorem gap_app (p q : S.pred X) : gap (f p) (f q) = gap p q := by
  rw [gap, gap, ← f.app_inf, rk_app, rk_app]

@[simp] theorem rdist_app (p q : S.pred X) : rdist (f p) (f q) = rdist p q := by
  rw [rdist, rdist, gap_app, gap_app]

@[simp] theorem dist_app (p q : S.pred X) : dist (f p) (f q) = dist p q := f.rdist_app p q

/-- The underlying rank homomorphism at a sort. -/
def hom (X : C) : RankHom (S.pred X) (T.pred X) where
  toFun := f.app
  map_sup' := f.app_sup
  map_inf' := f.app_inf
  map_top' := f.app_top
  map_bot' := f.app_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul, rk_app]

@[simp] theorem hom_apply (p : S.pred X) : f.hom X p = f p := rfl

@[simp] theorem hom_scale : (f.hom X).scale = 1 := rfl

end OAI.NumberTheory.Langlands.RankPP.Emb
