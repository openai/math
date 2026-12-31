module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.UL
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-! # Carrying a varying specialization along an ultrafilter -/

public section
namespace OAI.NumberTheory.Langlands.WireSys.UL
open Filter

theorem carry {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} {S T : I → WireSys C}
    {A B : WireSys C} (a : UL U S A) (b : UL U T B) (f : ∀ i, (S i).Spec (T i)) :
    ∃ g : A.Spec B, ∀ {X} (p : ∀ i, (S i).pred X),
      g.sp (a.cls p) = b.cls (fun i => (f i).sp (p i)) := by
  let g {X} (p : A.pred X) := b.cls (fun i => (f i).sp ((a.surj p).choose i))
  have eq {X} (p) : @g X (a.cls p) = b.cls (fun i => (f i).sp (p i)) := by
    refine b.eq_iff.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (f i).dist_sp_le _ _) ?_)
    exact a.eq_iff.mp (a.surj _).choose_spec
  refine ⟨{ sp := g
            sp_bot := by intro X; rw [← a.cls_bot, eq]; simp
            sp_top := by intro X; rw [← a.cls_top, eq]; simp
            inc := ?_
            rk_sp := ?_
            sp_cyl := ?_ }, eq⟩
  · intro X Y v p q h
    obtain ⟨p,rfl⟩ := a.surj p
    obtain ⟨q,rfl⟩ := a.surj q
    rw [← sup_eq_right.mpr h, ← a.cls_map, ← a.cls_sup, eq, eq, ← b.cls_map]
    exact b.cls_le (Eventually.of_forall fun i => (f i).inc _ le_sup_left)
  · intro X p
    obtain ⟨p,rfl⟩ := a.surj p
    rw [eq]
    exact tendsto_nhds_unique (b.tendsto_rk _)
      ((a.tendsto_rk p).congr (fun i => ((f i).rk_sp (p i)).symm))
  · intro Y X p
    obtain ⟨p,rfl⟩ := a.surj p
    rw [← a.cls_cyl, eq, eq, ← b.cls_cyl]
    exact congrArg _ (funext fun i => (f i).sp_cyl Y (p i))

end OAI.NumberTheory.Langlands.WireSys.UL
