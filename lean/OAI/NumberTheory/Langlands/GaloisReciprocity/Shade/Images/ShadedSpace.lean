module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shade.Images.Shaded
public import OAI.NumberTheory.Langlands.BoothUnit
import OAI.NumberTheory.Langlands.BlochKato.World.Bare

/-!
# Two wound readings, in predicate space
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Shade.Images

open ArithmeticIntersections Packet BlochKato OrderDual _root_.MeasureTheory

variable {S T : Space}

private lemma prod {a b : T.pred Mat.one} (d : Apart a b) :
    rk (a ⊓ b) = rk a * rk b := by
  have h := (World.space_bare T).rk_inf (x := toDual a) (y := toDual b) d
  simp only [World.rk_dual,ofDual_inf,ofDual_toDual,← T.rk_eq] at h
  linarith [rk_sup_add_rk_inf a b]

private lemma distrib {a x y : T.pred Mat.one} (hx : Apart a x) (hy : Apart a y)
    (hi : Apart a (x ⊓ y)) (hs : Apart a (x ⊔ y)) :
    a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y) := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
  have e := rk_sup_add_rk_inf (a ⊓ x) (a ⊓ y)
  rw [show a ⊓ x ⊓ (a ⊓ y) = a ⊓ (x ⊓ y) by
      simp only [inf_assoc,inf_left_comm x a,inf_left_idem], prod hi, prod hx, prod hy] at e
  rw [prod hs]
  linarith [congrArg (rk a * ·) (rk_sup_add_rk_inf x y)]

lemma wound_space {s : Shade (S.pred Mat.one)ᵒᵈ} {f R x}
    (h : s.Images x f R) [NullSingletonClass x.law]
    (e : S.NomEmb T)
    {U : ℝ → T.pred Mat.one} (hU : Antitone U)
    (ha : ∀ c A, Apart (U c) (s.frame A)) :
    (⨆ j, U (s.y j) ⊓ e (ofDual (s.frame.other j))) =
      ⨆ t, U (f t) ⊓ e (ofDual (x.ge t)) := by
  have iso : Isometry (fun a : S.pred Mat.one => e a) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [RankMetric.dist_eq_rdist,RankMetric.dist_eq_rdist,rdist_eq,rdist_eq,
      ← e.app_sup,← e.app_inf,T.rk_eq,T.rk_eq,e.len_app,e.len_app,
      S.rk_eq,S.rk_eq]
  refine h.wound hU (e := fun a => e (ofDual a)) (fun _ _ h => e.app_le_app.mpr h)
    (by simp) (by simp) iso.continuous ?_
  intro c A B
  have d (A) : Apart (U c) (e (ofDual (s.frame A))) := e.apart_app.mpr (ha c A)
  rw [s.frame.inter,ofDual_inf,e.app_sup]
  exact (distrib (d _) (d _)
    (by simpa [s.frame.union] using d (A ∪ B))
    (by simpa [s.frame.inter] using d (A ∩ B))).le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Shade.Images
