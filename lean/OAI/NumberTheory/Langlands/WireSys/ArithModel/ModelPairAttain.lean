module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPair
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Attaining from decoded pair approximations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac


open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} (M : S.ArithModel) {X Y : C}

theorem push_pair (p : S.pred (X ⊗ₒ Y)) :
    (M.mulGen X Y).hom.push (M.pair X Y p) = M.cut p := by
  rw [pair_pull,mulGen_eq]
  exact (M.mulGen X Y).hom_epic.push_pull _

theorem d_pair (p : S.pred (X ⊗ₒ Y)) :
    ((M.bundle X).tensor (M.bundle Y)).d (M.pair X Y p) = M.d p := by
  rw [d, ← M.push_pair]
  exact (Bundle.d_map_iso _ _ (M.mulObj X Y) _).symm

theorem attain_pair [S.Attained] (x : (M.bundle X).Cut)
    (h : ∀ ε > (0 : ℝ), ∃ (Y : C) (q : S.pred (X ⊗ₒ Y)), 0 < (M.bundle Y).rank ∧
      dist ((tRight (M.bundle Y).gen).sub x) (M.pair X Y q) < ε * (M.bundle Y).rank) :
    ∃ p, M.cut p = x := by
  refine M.emb.attainClosed_range ?_
  intro ε hε
  obtain ⟨Y,q,hY,d⟩ := h ε hε
  have e : (M.R.wireOver M.F).mass Y = (M.bundle Y).rank := Sb.rk_top _
  refine ⟨Y,M.emb q,by rwa [e],M.emb.app_mem_range _,?_⟩
  rw [e]
  change dist (((M.F.seq M.R.genT).mul X Y).hom.push _) (M.cut _) < _
  rw [mulGen_eq, ← M.push_pair]
  exact (Mor.dist_push_le ..).trans_lt d

end OAI.NumberTheory.Langlands.WireSys.ArithModel
