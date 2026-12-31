module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Paint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MovePremise
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# Mask equivariance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] (A : T.Atlas) [A.Valid] {w : ℝ}

variable [T.ProductLaws]

attribute [local instance] sideFin

namespace Move

variable {I : Type} [Finite I] {x : I} (m : Move T x y)

theorem emb_mask (hw : 0 ≤ w) {f : Paint T x} {g : Paint T y}
    (h : ∀ i, g (m.diag i) = (f i).right (m.shift i.1))
    (hz : ∀ j, j ∉ Set.range m.diag → g j = 0) :
    m.emb (mask A hw f) = mask A hw g := by
  have he (i : Side x) : m.emb (A.kernel i.1 hw (f i)) =
      A.kernel (m.diag i).1 hw (g (m.diag i)) := by
    rw [emb_eq, h, A.act_kernel, A.reindex_kernel]
    rfl
  rw [mask, RawPP.Hom.app_finset_inf, mask]
  simp only [he]
  refine le_antisymm (Finset.le_inf fun j _ => ?_) (Finset.le_inf fun i _ =>
    Finset.inf_le (Finset.mem_univ _))
  by_cases hj : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := hj
    exact Finset.inf_le (Finset.mem_univ _)
  rw [hz j hj, A.kernel_zero]
  exact le_top


end Move

theorem act_mask (hw : 0 ≤ w) {f g : Paint T y} (u : J → T.Z)
    (h : ∀ i, g i = (f i).right (u i.1)) :
    T.act u (mask A hw f) = mask A hw g := by
  rw [← Move.emb_motion (x := y)]
  exact Move.emb_mask _ _ _ h (fun j hj => (hj ⟨j,rfl⟩).elim)

theorem act_mask_patt (hw : 0 ≤ w) (p : Pattern T y)
    (u : J → T.Z) (hu : u y = 1) :
    T.act u (mask A hw p.loss) = mask A hw ((Move.motion u).pat p).loss := by
  apply act_mask
  intro i
  ext a
  rw [Profile.right_apply, Pattern.loss_apply, Pattern.loss_apply]
  erw [(Move.motion u).pat_diag p i]
  simp [Move.factor, Move.motion, hu]

theorem stage_mask (hw : 0 ≤ w) {p : Pattern T y} {L} (hp : p.At L) :
    (T.stages (fun _ => L)).mem (mask A hw p.loss) := by
  rw [mem_stages]
  intro j
  rw [mem_stage]
  intro k hk
  rw [actAt_eq]
  apply act_mask
  intro i
  ext a
  rw [Profile.right_apply, Pattern.loss_apply, Pattern.loss_apply]
  rw [hp i a (a * _)]
  rw [map_mul,map_inv]
  have e : TimeGroup.map L.proj (T.here j (1,k) i.1) = 1 := by
    by_cases h : i.1 = j
    · rw [h, T.here_self]
      exact Prod.ext rfl ((L.proj_eq_one _).mpr hk)
    rw [T.here_ne h, map_one]
  rw [e,inv_one,mul_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
