module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSPack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.Weight.WeightHom
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# From abstract to BS packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace Normalize

open Optimization.Langlands

private def wt (A : Reg R) : PosReal := ⟨A.b.rank⁻¹, inv_pos.mpr A.pos⟩
private abbrev Cut (A : Reg R) := Weight (wt A) A.Cut
private abbrev into (A : Reg R) := Weight.mkRankHom (wt A) A.Cut
private abbrev outOf (A : Reg R) := Weight.valRankHom (wt A) A.Cut

omit [Coherent R] in
private lemma norm (A : Reg R) : rk (⊤ : Cut A) = 1 := by
  rw [Weight.rk_def, Weight.val_top, A.rk_top]
  exact inv_mul_cancel₀ A.pos.ne'

private def pair [NeutralTensor R] (A B : Reg R) :
    IndepPair (Cut A) (Cut B) (Cut (A ⊗ᵣ B)) where
  left := (into _).toBoundedLatticeHom.comp
    ((Sb.pair ..).left.comp (outOf A).toBoundedLatticeHom)
  right := (into _).toBoundedLatticeHom.comp
    ((Sb.pair ..).right.comp (outOf B).toBoundedLatticeHom)
  rk_inf x y := by
    let P := Sb.pair A.b.gen B.b.gen
    rw [Weight.rk_def, Weight.rk_def x, Weight.rk_def y]
    change (A ⊗ᵣ B).b.rank⁻¹ * rk (P.left x.val ⊓ P.right y.val) =
      A.b.rank⁻¹ * rk x.val * (B.b.rank⁻¹ * rk y.val)
    rw [P.rk_inf, Reg.rank_tensor, mul_inv]
    ring

private def score (F : BS A) : Score (Cut A) := (into A).mapScore F.s

variable (F G : BS A)

private lemma mean : (score F).mean = F.mean := by
  rw [BS.mean, ← RankHom.nmean_mapScore (into A) (wt A).property]
  rw [Score.nmean, norm, div_one, score]

private lemma d : (score F).d2 (score G) = F.d G := by
  rw [BS.d, ← RankHom.nd2_mapScore (into A) (wt A).property,
    Score.nd2, norm, Real.sqrt_one, div_one, score, score]

private lemma zero : score (0 : BS A) = 0 := (into A).mapScore_zero

private lemma action : Thermal.action (score F) (score G) = F.heat G 1 := by
  rw [BS.heat, ← RankHom.npairLaw_mapScore (into A) (wt A).property]
  simp only [Thermal.action, score, Score.npairLaw, norm, inv_one, ENNReal.ofReal_one,
    one_smul, one_mul]

private lemma score_roof {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → BS A) :
    score (BS.roof X) = Finset.univ.sup' Finset.univ_nonempty (fun i => score (X i)) := by
  rw [score, BS.roof_s]
  exact Finset.apply_sup'_eq_sup'_comp _ _ (RankHom.mapScore_sup (into A))

variable [NeutralTensor R]

private lemma tensor (H : BS B) :
    score (F ⊗ₛ H) = (pair A B).tensor (score F) (score H) := by
  rw [score, score, score, BS.tensor_s, Score.tensor]
  exact IndepPair.mapScore_tensor _ F.s H.s (pair A B) _ _ _ fun _ _ => rfl

private def step (A : Reg R) (n : ℕ) :
    IndepPair (Cut (A.tower n)) (Cut A) (Cut (A.tower (n+1))) :=
  pair _ _

private lemma word (w : List ℝ) :
    Thermal.word (step A) (score F) w = score (F.word w) := by
  induction w with
  | nil => exact zero.symm
  | cons t w ih =>
    rw [Thermal.word, BS.word, ih, tensor]
    rw [show score (F.scale t) = (score F).scale t from (into A).mapScore_scale _ t]
    rfl

variable {N : ℕ}

private def legs (X : Fin N → BS A) : Option (Fin N) → Score (Cut A)
  | none => score F
  | some j => score (X j)

private lemma test [NeZero N] {X : Fin N → BS A} {P : ℕ} (h : BS.Test P F X) :
    Thermal.Test P (legs F X) (step A) where
  norm := norm A
  norm_zero := norm _
  bounded
    | none => F.bd.mapScore _
    | some j => (X j).bd.mapScore _
  centered
    | none => (mean F).trans h.center
    | some j => (mean (X j)).trans (h.centers j)
  small i := by
    rw [← zero]
    cases i with
    | none => rw [legs, d]; exact h.small
    | some j => rw [legs, d]; exact h.smalls j
  lower j := by rw [legs, legs, d]; exact h.lower j
  upper j := by rw [legs, legs, d]; exact h.upper j
  heat := by
    obtain ⟨η,e,g⟩ := h.heat
    refine ⟨η, e, fun w hw b => ?_⟩
    simp only [Thermal.roof, legs, word]
    rw [← score_roof (fun j => (X j).word w), action]
    exact g _ hw b

theorem packingOfThermal (h : Thermal.Packing.{0}) : BS.Packing R := by
  intro P N i p n A F X t
  obtain ⟨i,j,ne,b⟩ := h P N p n _ _ (test F t)
  rw [legs, legs, d] at b
  exact ⟨i,j,ne,b⟩

end Normalize
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
