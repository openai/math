module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bake
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-! Projecting trimmed coal onto a grade piece. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT ArithmeticShtukas
open scoped Ac

lemma PIT.Lamp.ν_gap {B : Bench} (p : Lamp B) {X : p.C} (s : Sb X) :
    p.ν s.quot = p.factor * gap ⊤ (s ⊔ p.deep X) := by
  have t : s.proj.push (p.deep X) = p.deep s.quot := by
    rw [deep,deep,← Mor.range_seq,← show s.proj ≫ₐ _ = _ ≫ₐ s.proj from p.τ.natural _]
    exact s.proj_epic.range_seq _
  have top : s.proj.push ⊤ = ⊤ := (s.proj.push_top).trans s.proj_epic.range
  have back : s.proj.pull (p.deep s.quot) = s ⊔ p.deep X := by
    rw [← t,Mor.pull_push,Sb.ker_proj,sup_comm]
  rw [← back, ← Mor.gap_gc,top, gap,top_inf_eq]
  have add := (len _).sb_add_quot (p.deep s.quot)
  change p.factor * len _ (p.deep _).quot =
    p.factor * ((len _).sb ⊤ - (len _).sb (p.deep s.quot))
  rw [Length.sb_top,← add,add_sub_cancel_left]

namespace Palet

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {X Y : N} (a : Coal X)
variable (f : Mor X Y)

lemma plume_send :
    G.plume (a.send f) = G.map (f ▷ₐ _) (G.plume a) :=
  G.map_seq ..

lemma famine_send (H L : G.Cut X)
    (high : G.map f H = ⊤)
    (depth : ∀ E, G.Cut (Y ⊗ₒ E))
    (low : ∀ E, G.wr (G.map f L) E ≤ depth E) :
    gap ⊤ ((G.ev.map (a.send f).p).range ⊔ depth (a.send f).F) ≤
      G.famine H L a := by
  let f₀ := f ▷ₐ a.F
  have top : G.map f₀ (G.wr H a.F) = ⊤ := by rw [G.map_wr,high,G.wr_top]
  have less :
      G.map f₀ (G.plume a ⊔ G.wr L a.F) ≤
      (G.ev.map (a.send f).p).range ⊔ depth a.F := by
    rw [G.map_sup,G.map_wr]
    exact sup_le_sup
      (le_trans (G.plume_send a f).ge (G.ev.map (a.send f).p).push_top.le)
      (low _)
  apply (gap_anti_right less (⊤ : G.Cut (Y ⊗ₒ a.F))).trans
  rw [← top]
  exact (G.ev.map f₀).gap_push _ _

end Palet
end OAI.NumberTheory.Langlands.LatticeModifications
