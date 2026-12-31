module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Metric properties of embeddings and cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y : C}

theorem lipschitz_cyl (Y : C) :
    LipschitzWith ⟨S.mass Y, S.mass_nonneg Y⟩ (S.ten.cyl Y (X := X)) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [S.dist_cyl, mul_comm]
    exact le_rfl

theorem continuous_cyl (Y : C) :
    Continuous (S.ten.cyl Y (X := X)) :=
  (S.lipschitz_cyl Y).continuous

theorem continuous_lcyl (Y : C) : Continuous (fun p : S.pred X => S.ten.lcyl Y p) := by
  have : LipschitzWith ⟨S.mass Y, S.mass_nonneg Y⟩
      (fun p : S.pred X => S.ten.lcyl Y p) :=
    LipschitzWith.of_dist_le_mul fun p q => (S.dist_lcyl Y p q).le
  exact this.continuous

variable {S} {T : WireSys C}

theorem Emb.isometry (f : S.Emb T) : Isometry (f.app (X := X)) :=
  Isometry.of_dist_eq f.dist_app

theorem Emb.continuous (f : S.Emb T) : Continuous (f.app (X := X)) :=
  f.isometry.continuous

end OAI.NumberTheory.Langlands.WireSys
