module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.Score.ScoreDualAdd
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Reversing degrees and slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open OrderDual MeasureTheory

namespace Score

variable {L : Type*} [CompleteLattice L]

theorem dual_ind_addConst_one (x : L) :
    (ind x).dual.addConst 1 = ind (toDual x) := by
  apply Score.ext
  funext t
  rw [ge_addConst, ge_dual, gt_ind, ge_ind]
  split_ifs <;> first | rfl | linarith

theorem Bounded.dual {F : Score L} (h : F.Bounded) : F.dual.Bounded :=
  let ⟨_,_,hr⟩ := h
  ⟨_,_,hr.dual⟩

variable [Ranked L] [CutOK L]

theorem dual_pair_ind {F : Score L} (hf : F.L1) (x : L) :
    F.dual.pair (ind (toDual x)) = F.pair (ind x) - F.mean := by
  have r := F.dual.realizes_fst (ind x).dual
  have s := F.dual.realizes_snd (ind x).dual
  rw [← dual_ind_addConst_one, ← pair_dual F, sub_eq_add_neg, ← mean_dual F,
    r.pair (s.addConst _), r.pair s, r.mean]
  simp_rw [mul_add,mul_one]
  exact integral_add (r.integrable_mul_right s hf.dual (bounded_ind _).dual) (r.integrable hf.dual)

end Score

/-- A rank-reversing isomorphism of lattices. -/
structure RankFlip (L M : Type*)
    [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M] where
  iso : Lᵒᵈ ≃o M
  rank (x : L) : rk (iso (toDual x)) = rk (⊤ : L) - rk x

namespace RankFlip

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
  (r : RankFlip L M)

instance : CoeFun (RankFlip L M) (fun _ => L → M) := ⟨fun r x => r.iso (toDual x)⟩

theorem rk_apply (x : L) : rk (r x) = rk (⊤ : L) - rk x := r.rank x

theorem surjective : Function.Surjective r := r.iso.surjective

def Reverses (D : Degree L) (E : Degree M) : Prop := ∀ x, E (r x) = D x - D ⊤

variable [CutOK L]

def hom : RankHom Lᵒᵈ M where
  toBoundedLatticeHom := r.iso
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    change rk (r (ofDual x)) = 1 * rk (toDual (ofDual x))
    rw [rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add, one_mul, rk_apply]

@[simp] theorem scale_hom : r.hom.scale = 1 := rfl

variable [CutOK M]

def score (F : Score L) : Score M := r.hom.mapScore F.dual

theorem ge_score (F : Score L) (t : ℝ) : (r.score F).ge t = r (F.gt (-t)) := rfl

theorem gt_score (F : Score L) (t : ℝ) : (r.score F).gt t = r (F.ge (-t)) := by
  rw [score, RankHom.gt_mapScore, Score.gt_dual]; rfl

theorem score_add (F G : Score L) : r.score (F + G) = r.score F + r.score G := by
  simp only [score, Score.dual_add, RankHom.mapScore_add]

theorem law_score (F : Score L) : (r.score F).law = F.law.map Neg.neg := by
  simp [score, Score.law_dual]

theorem finiteStep_score {F : Score L} (hf : F.FiniteStep) : (r.score F).FiniteStep :=
  hf.dual.mapScore _

theorem l1_score {F : Score L} (hf : F.L1) : (r.score F).L1 := hf.dual.mapScore _

theorem reverses_score {F : Score L} (hf : F.L1) :
    r.Reverses F.degree (r.score F).degree := by
  intro x
  rw [Score.degree_apply (r.l1_score hf), Score.degree_apply hf, Score.degree_apply hf]
  change (↑((r.hom.mapScore F.dual).pair (.ind (r.hom (toDual x)))) : EReal) = _
  rw [← RankHom.mapScore_ind, RankHom.pair_mapScore, scale_hom, one_mul,
    Score.dual_pair_ind hf, Score.pair_ind_top, EReal.coe_sub]

variable {r} {D : Degree L} {E : Degree M}

omit [CutOK L] [CutOK M] in
theorem Reverses.zero : r.Reverses 0 0 := by intro; simp

omit [CutOK L] [CutOK M] in
theorem Reverses.add {D' : Degree L} {E' : Degree M} (h : r.Reverses D E) (h' : r.Reverses D' E') :
    r.Reverses (D + D') (E + E') := by
  intro x
  simp only [Degree.add_apply, h x, h' x]
  exact (EReal.add_sub_add_comm (.inl D.top_ne_bot) (.inl (D.ne_top _))).symm

theorem Reverses.hn (h : r.Reverses D E) : E.hn = r.score D.hn := by
  symm
  refine Degree.eq_hn_of_gt fun t => ?_
  rw [gt_score, Degree.isOpt_iff_forall_le]
  have e (x : L) : E.net t (r x) =
      D.net (-t) x + ↑(-(D.total + t * rk (⊤ : L))) := by
    rw [Degree.net, h x, Degree.net, rk_apply, ← D.coe_total]
    simp only [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
    congr 2
    ring
  intro y
  obtain ⟨x,rfl⟩ := r.surjective y
  rw [e,e]
  exact add_le_add ((D.isOpt_iff_forall_le _ _).mp (D.opt_hn_ge _) _) le_rfl

theorem Reverses.law (h : r.Reverses D E) : E.hn.law = D.hn.law.map Neg.neg := by
  rw [h.hn,law_score]

variable {L' M' N N' : Type*}
  [CompleteLattice N] [Ranked N] [CutOK N]
  [CompleteLattice L'] [Ranked L'] [CutOK L']
  [CompleteLattice M'] [Ranked M'] [CutOK M']
  [CompleteLattice N'] [Ranked N'] [CutOK N']

theorem score_mapScore (a : RankFlip L L') (b : RankFlip M M')
    (f : RankHom L M) (g : RankHom L' M') (h : ∀ x, b (f x) = g (a x)) (F : Score L) :
    b.score (f.mapScore F) = g.mapScore (a.score F) := by
  apply Score.ext_gt
  intro t
  rw [gt_score, RankHom.ge_mapScore, RankHom.gt_mapScore, gt_score]
  exact h _

theorem score_tensor (a : RankFlip L L') (b : RankFlip M M') (c : RankFlip N N')
    (P : IndepPair L M N) (Q : IndepPair L' M' N')
    (hl : ∀ x, c (P.left x) = Q.left (a x)) (hr : ∀ y, c (P.right y) = Q.right (b y))
    (F : Score L) (G : Score M) :
    c.score (P.tensor F G) = Q.tensor (a.score F) (b.score G) := by
  rw [IndepPair.tensor, score_add, IndepPair.tensor, score_mapScore a c _ Q.leftHom hl,
    score_mapScore b c _ Q.rightHom hr]

end RankFlip
end OAI.NumberTheory.Langlands
