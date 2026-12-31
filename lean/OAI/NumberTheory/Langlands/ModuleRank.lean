module

public import OAI.NumberTheory.Langlands.ActionA.Measured
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Rank criterion for measured actions
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {A B C : Ac}
  [Abel A] [Measured A] [Abel B] [Measured B] [Abel C] [Measured C]

/-- Rank multiplicativity for a measured bifunctor. -/
theorem BiAF.rk_map (F : BiAF A B C) (hl : ∀ X, (F.left X).Scales (len A X))
    (hr : ∀ Y, (F.right Y).Exact)
    {X X' : A} {Y Y' : B} (f : Mor X X') (g : Mor Y Y') :
    (len C).rk (F.map f g) = (len A).rk f * (len B).rk g := by
  have e : F.map f g = (F.right Y).map f.factor ≫ₐ
      (F.left f.range.obj).map g ≫ₐ (F.right Y').map f.range.incl := by
    dsimp only [right, left]
    rw [← F.map_seq, ← F.map_seq, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq, Mor.factor_incl]
  rw [e, (len C).rk_epic_seq ((hr _).map_epic f.factor_epic),
    (len C).rk_seq_monic _ ((hr _).map_monic f.range.incl_monic)]
  exact (hl _).rk_mul _

namespace ActionA

variable [Tensor A] {S : ActionA C A}

theorem IsMeasured.rk_map (h : S.IsMeasured) {X Y : C} {a b : A}
    (f : Mor X Y) (g : Mor a b) :
    (len C).rk (S.map f g) = (len C).rk f * (len A).rk g :=
  S.toBiAF.rk_map h.left_scales h.right_exact _ _

theorem isMeasured_iff_rk :
    S.IsMeasured ↔ ∀ ⦃X Y : C⦄ ⦃a b : A⦄ (f : Mor X Y) (g : Mor a b),
      (len C).rk (S.map f g) = (len C).rk f * (len A).rk g := by
  refine ⟨fun h _ _ _ _ => h.rk_map, fun h => ?_⟩
  have l X : (S.left X).Scales (len C X) := by
    refine (AF.scales_iff_rk ((len C).nonneg X)).mpr (fun _ _ g => ?_)
    exact (h (aid X) g).trans (by rw [Length.rk_aid])
  have r a : (S.right a).Scales (len A a) := by
    refine (AF.scales_iff_rk ((len A).nonneg a)).mpr (fun _ _ f => ?_)
    rw [mul_comm]
    exact (h f (aid a)).trans (by rw [Length.rk_aid])
  exact ⟨fun X => (l X).exact, fun a => (r a).exact, fun X a => (l X).len_mul a⟩

end ActionA

end OAI.NumberTheory.Langlands
