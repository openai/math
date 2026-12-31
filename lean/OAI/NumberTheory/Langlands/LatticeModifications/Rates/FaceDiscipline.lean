module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stake
public import OAI.NumberTheory.Langlands.Resid.Good.OppositeResid
public import OAI.NumberTheory.Langlands.Portrait.PortraitFace

import OAI.NumberTheory.Langlands.GaussianPair.Chernoff
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Pricing loss on residue
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open EN LForm.Cell

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}

variable [TangentAPI.{0, 0}] [ResidueKit.{0}] [Subsingleton (Eval C)] [BT.AptAPI.{0}]

variable {B : FB C} {x : State G A}
  (q : Studio V) (a : Portrait (V.draw x) B)

/-- Displayed residue log. -/
abbrev panel (a : Portrait (V.draw x) B) (y : State G A) := a.resid.log (V.draw y)

include q

omit [VelocityKit] in
lemma panel_bound (y : State G A) {k : ℝ} (hk : 0 ≤ k) (u : ℝ) :
    rk ((panel a y).ge u) ≤ Real.exp ((k*dist x y)^2/2 - k*u) := by
  have h := (q.good.pair_portrait a y y).chernoff_inf u u hk (le_refl 0)
  rw [inf_idem] at h
  refine h.trans_eq ?_
  congr 1
  ring

attribute [local instance] BT.Flat.cat

omit [VelocityKit] in
lemma panel_disjoint {y z : State G A} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x = interp y z t) {u v : ℝ} (hu : 0 < (1-t)*u + t*v) :
    Disjoint ((panel a y).ge u) ((panel a z).ge v) :=
  a.resid.good.opposite (q.good.gaussianStates _) ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ht ht'
    (by rw [hx, q.good.draw_interp]) hu

namespace Stake
variable (u : Stake G A) {s : Sb (R.fiber.wire A)} {k : ℝ}

omit [TangentAPI] in
lemma face_cut :
    a.face (u.cut V) = (panel a (u.dir.ray x 1)).ge u.line := by
  rw [cut, ← a.ge_velocity, q.good.ray]

/-- Little overlap with high directions. -/
lemma avoid (hs : s ≤ u.cut V) (y : State G A) (c m : ℝ)
    (hm : ∀ v, Bias u.dir x y v → v + m ≤ c) (hk : 0 ≤ k) :
    rk (a.face s ⊓ (panel a y).ge c) ≤ toll u.tax m (dist x y) k := by
  refine (rk_mono (inf_le_inf (a.face_mono hs) le_rfl)).trans ?_
  rw [u.face_cut q, inf_comm]
  refine ((q.good.pair_portrait a y _).chernoff_inf _ _ hk zero_le_one).trans ?_
  unfold toll tax
  rw [dist_comm x (u.dir.ray ..), Tits.dist_ray_base _ _ zero_le_one, one_mul]
  apply Real.exp_le_exp.mpr
  linear_combination k * hm _ (q.good.bias_portrait a y u.dir)

/-- Most of the residue face is visible above the threshold on forward directions. -/
lemma shield (hs : s ≤ u.cut V) (y : State G A) (c m : ℝ)
    (hm : ∀ v, Bias u.dir x y v → c + m ≤ v) (hk : 0 ≤ k) :
    gap (a.face s) ((panel a y).ge c) ≤ toll u.tax m (dist x y) k := by
  refine (gap_mono_left (a.face_mono hs) _).trans ?_
  rw [u.face_cut q]
  refine ((q.good.pair_portrait a _ y).chernoff_gap _ _ zero_le_one
    (neg_nonpos.mpr hk)).trans ?_
  unfold toll tax
  rw [dist_comm x (u.dir.ray ..), Tits.dist_ray_base _ _ zero_le_one, one_mul,
    Score.pair_comm]
  apply Real.exp_le_exp.mpr
  linear_combination k * hm _ (q.good.bias_portrait a y u.dir)

end Stake
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
