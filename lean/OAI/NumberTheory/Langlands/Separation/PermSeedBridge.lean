module

public import OAI.NumberTheory.Langlands.Separation.PermSeed
public import OAI.Probability.Langlands.WeightedSep.API
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Separation.PermSeedWeak

/-!
# From Gaussian and weighted separation to permutation seed
-/

namespace OAI.NumberTheory.Langlands.Separation

open Filter Probability.Langlands.WeightedSep Score

private theorem ind_nd2 {Λ : Type*} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ]
    (x y : Λ) : (ind x).nd2 (ind y)^2 = nrdist x y := by
  rw [nd2_sq (bounded_ind _).l2 (bounded_ind _).l2]
  simp only [npair, ind_pair_ind, inf_idem, nrdist, rdist, gap, inf_comm y x]
  ring

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
    {I J : Type} [Finite I] [Finite J]

private theorem switch_ind (U : Sb (copies I E)) :
    (ind U).switch ^ 2 = cutSwitch U := by
  simp only [switch, replicate, tile, RankHom.mapScore_ind, ind_nd2]
  rfl

private theorem disp_ind [QLinear C] (U : Sb (copies I E))
    (g : MatIso (J × I) (J × I)) :
    ((ind U).replicate J).nd2 (g.act ((ind U).replicate J)) ^ 2 = cutDisp g U := by
  simp only [replicate, tile, RankHom.mapScore_ind, MatIso.act, ind_nd2]
  rfl

public theorem primitive_weak {P : ClassPred} (h : Primitive P) : UniformWeak P := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro δ hd
  obtain ⟨a,ha,h⟩ := h (δ^2) (by positivity)
  have lim : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨a,ha,?_⟩
  filter_upwards [lim.eventually h] with m h R _ _ _ _ hp k hk X Y _ _ hx hy g
  have : Nonempty Y := (Nat.card_pos_iff.mp (by rw [hy]; positivity)).1
  obtain ⟨E,hE,U,hs,hg⟩ := h R hp X Y hx (by
    rw [hy]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc a]
    push_cast
    exact mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))) g
  refine ⟨E,hE,ind U,(inRange_ind U).mono (by norm_num) le_rfl, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (nd2_nonneg ..)
    rw [← switch_ind] at hs
    exact le_trans (by norm_num) hs
  · apply le_of_sq_le_sq _ hd.le
    rwa [disp_ind]

universe u

public theorem seedBridge (hn : NormalAPI.{u}) [Results.{u}] :
    PermSeedAPI.{u} where
  from_weak _ h := h.permSeed
  separating := primitive_weak (Results.primitive hn.1)

end OAI.NumberTheory.Langlands.Separation
