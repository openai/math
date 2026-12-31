module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Battery extension of a wire system

A PP morphism with an extra factor on the left, compatible with
right cylinders and rank. No unit-size requirement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T U : WireSys C} {X Y Z H K : C}

structure Loader (S T : WireSys C) (H : C) where
  cut : {X : C} → S.pred X → T.pred (H ⊗ₒ X)
  mass (X : C) : T.mass X = S.mass X
  rank {X : C} (p : S.pred X) : rk (cut p) = T.mass H * rk p
  inf {X : C} (p q : S.pred X) : cut (p ⊓ q) = cut p ⊓ cut q
  pre {X Y : C} (f : Mor X Y) (p : S.pred Y) :
    cut (S.pre f p) = T.pre (H ◁ₐ f) (cut p)
  cyl {X : C} (Y : C) (p : S.pred X) :
    cut (S.ten.cyl Y p) = T.ten.cyl12 Y (cut p)

namespace Loader

variable (L : S.Loader T H) (p q : S.pred X)

theorem mono : Monotone (L.cut (X := X)) := by
  intro p q h
  rw [← inf_eq_left, ← L.inf, inf_eq_left.mpr h]

theorem top : L.cut (⊤ : S.pred X) = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [L.rank, rk_top, rk_top, mass_tensor, L.mass X])

theorem bot : L.cut (⊥ : S.pred X) = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [L.rank])).symm

theorem sup : L.cut (p ⊔ q) = L.cut p ⊔ L.cut q := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (L.mono le_sup_left) (L.mono le_sup_right))
  have h := rk_sup_add_rk_inf (L.cut p) (L.cut q)
  rw [← L.inf, L.rank, L.rank, L.rank, ← mul_add, ← rk_sup_add_rk_inf p q,
    mul_add] at h
  rw [L.rank]
  exact le_of_eq (add_right_cancel h).symm

theorem map (f : Mor X Y) : L.cut (S.map f p) = T.map (H ◁ₐ f) (L.cut p) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [T.map_le_iff, ← L.pre]
    exact L.mono (S.map_le_iff.mp le_rfl)
  · rw [L.rank, S.rk_map_eq_sub, T.rk_map_eq_sub, mul_sub, ← L.rank, ← L.rank,
      L.inf, L.pre, L.bot]

def hom : S.Hom (T.toRawPP.pull (tLeft H)) where
  app := L.cut
  app_top := L.top
  app_bot := L.bot
  app_sup := L.sup
  app_inf := L.inf
  app_pre := L.pre
  app_map f p := L.map p f

theorem distance : dist (L.cut p) (L.cut q) = T.mass H * dist p q := by
  simp only [dist_eq_rdist, rdist_eq, ← L.sup, ← L.inf, L.rank, mul_sub]

def source (e : U.Emb S) : U.Loader T H where
  cut p := L.cut (e p)
  mass X := (L.mass X).trans (e.mass_eq X).symm
  rank p := by rw [L.rank, e.rk_app]
  inf p q := by rw [e.app_inf, L.inf]
  pre f p := by rw [e.app_pre, L.pre]
  cyl Y p := by rw [e.app_cyl, L.cyl]

def target (e : T.Emb U) : S.Loader U H where
  cut p := e (L.cut p)
  mass X := (e.mass_eq X).symm.trans (L.mass X)
  rank p := by rw [e.rk_app, L.rank, e.mass_eq]
  inf p q := by rw [L.inf, e.app_inf]
  pre f p := by rw [L.pre, e.app_pre]
  cyl Y p := by rw [L.cyl, TensorPP.cyl12, e.app_map, e.app_cyl]; rfl

end Loader

end OAI.NumberTheory.Langlands.WireSys
