module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Canopy
public import OAI.NumberTheory.Langlands.BlochKato.Slim
public import OAI.NumberTheory.Langlands.BlochKato.StitchSupport
import OAI.NumberTheory.Langlands.GaloisReciprocity.Shade.Images.ShadedSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS

/-!
# Slim pleat reading as glow
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)

open ArithmeticIntersections Packet Mark Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)

namespace Canopy.Covers

open Analysis.Langlands

variable {b W} {L : b.Canopy W} {x f R} (h : L.Covers x f R)
include h

open OrderDual _root_.MeasureTheory ProbabilityTheory

lemma slim [Annuli.Pricer] (hb : b.Valid) {a θ} (ha : 0 ≤ a) (ht : R ≤ θ)
    {t} (ht' : Local t) (hs : (L.pleat a θ).Based t)
    {p : Pack} (hp : p.wire ∉ t) :
    (L.pleat a θ).slim W.fresh.emb false W.stage 0 p = b.glow W p x a θ f := by
  apply iSup_congr
  intro i
  let v (c : ℝ) := (a * (θ - c)).toNNReal • (b.patch C n i).toProfile
  let U (c : ℝ) := W.stage.slot p (.single 0 (v c))
  have hU : Antitone U := by
    intro c c' hc
    apply W.stage.mds.mono
    apply Finsupp.single_le_single.mpr
    intro z
    simp only [v,Profile.smul_apply]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hc θ) ha))) (by simp)
  have apart (c A) : Apart (U c) ((L i).frame A) := by
    refine ⟨{p.wire},t,Local.singleton _,ht',?_,hs i A,Set.disjoint_singleton_left.mpr hp⟩
    intro g hg
    unfold U; rw [← W.stage.slot_smul,p.supports g hg]
  have : NullSingletonClass (x i).law := by
    rw [h.law]
    exact nullSingletonClass_gaussianReal (by positivity)
  refine Eq.trans ?_ (((h.images i).wound_space W.fresh.emb hU apart).trans ?_)
  · apply iSup_congr
    intro j
    have hy := mul_nonneg ha (sub_nonneg.mpr
      ((abs_le.mp ((h.images i).bound j)).2.trans ht))
    dsimp only [U,v]
    rw [← Age.toProfile_smul (hb.patch_compact C n _), Real.coe_toNNReal _ hy]
    rfl
  · rw [← (show Function.Surjective (fun x : ℝ => -x) from fun y => ⟨_,neg_neg y⟩).iSup_comp]
    apply iSup_congr
    intro z
    dsimp only [U,v]
    rw [(h.images i).odd,sub_neg_eq_add]

end Canopy.Covers
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
