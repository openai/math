module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Distance comparing two cylinder cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {S : RankPP C} (T : TensorPP S.toRawPP) {X Y Z : C}

/-- Distance between cylinders on disjoint blocks. -/
def pairDist (p : S.pred X) (q : S.pred Y) : ℝ :=
  dist (T.cyl Y p) (T.lcyl X q)

theorem pairDist_comm (p : S.pred X) (q : S.pred Y) :
    T.pairDist p q = T.pairDist q p := by
  rw [pairDist, pairDist, ← S.dist_map_hom (tBraid X Y), T.braid_lcyl, dist_comm]
  rfl

theorem pairDist_iso (p : S.pred X) (e : IsoA Y Z) (q : S.pred Y) :
    T.pairDist p (S.map e.hom q) = T.pairDist p q := by
  rw [pairDist, ← T.cyl_iso e, T.lcyl_map]
  exact S.dist_map_hom ((IsoA.refl X).tensor e) _ _

theorem pairDist_cyl (Z : C) (c : ℝ)
    (hs : ∀ {X} (p q : S.pred X), dist (T.cyl Z p) (T.cyl Z q) = dist p q * c)
    (p : S.pred X) (q : S.pred Y) :
    T.pairDist p (T.cyl Z q) = T.pairDist p q * c := by
  rw [pairDist, ← T.cyl_assoc, T.lcyl_cyl_eq, cyl12, S.dist_map_hom, hs]
  rfl

theorem pairDist_lcyl (Z : C) (c : ℝ)
    (hs : ∀ {X} (p q : S.pred X), dist (T.cyl Z p) (T.cyl Z q) = dist p q * c)
    (p : S.pred X) (q : S.pred Y) :
    T.pairDist p (T.lcyl Z q) = T.pairDist p q * c := by
  rw [lcyl, pairDist_iso]
  exact pairDist_cyl T Z c hs p q

theorem pairDist_submod (p : S.pred X) (q r : S.pred Y) :
    T.pairDist p (q ⊔ r) + T.pairDist p (q ⊓ r) ≤ T.pairDist p q + T.pairDist p r := by
  simp only [pairDist, lcyl_sup, lcyl_inf, dist_eq_rdist]
  simpa only [sup_idem, inf_idem] using
    rdist_sup_add_rdist_inf (T.cyl Y p) (T.cyl Y p) (T.lcyl X q) (T.lcyl X r)

end OAI.NumberTheory.Langlands.TensorPP
