module

public import OAI.Yamabe.Index.GaugeFactors
public import OAI.Yamabe.Monopole.GaugeFactors
public import OAI.Yamabe.Monopole.QuaternionAd
public import OAI.Yamabe.Index.DoubletSymmetries
public import OAI.Yamabe.Index.SymbolSymmetries
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# Factoring a gauge factor's adjoint action

Together with the trivial line, the Lie algebra of any simple node
identifies with ℍ. The adjoint action factors into left and right actions,
interchanged by quaternion conjugation. The latter extends even outside
the local frame.
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Monopole
open scoped Quaternion

public noncomputable section

namespace Adjoint

local notation "A" => GaugeAlgebra →L[ℝ] GaugeAlgebra

/-- Coordinate formulae for a CLM arising from gauge action on the Lie algebra. -/
structure IsAdjointAction (g : CoveringGaugeGroup) (a : A) : Prop where
  pr (j) (v) : GaugeAlgebra.pr j (a v) = Sp1.ad (CoveringGaugeGroup.pr j g) (GaugeAlgebra.pr j v)
  last (v) : GaugeAlgebra.last (a v) = GaugeAlgebra.last v

/-- Flip imaginary coordinates. -/
def reflection : A := GaugeAlgebra.node none + GaugeAlgebra.node none - 1

private lemma pr_reflection (i : Fin 3) (v) : GaugeAlgebra.pr i
    (reflection v) = -GaugeAlgebra.pr i v := by
  simp [reflection]

private lemma last_reflection (v) : GaugeAlgebra.last (reflection v) = GaugeAlgebra.last v := by
  simp [reflection]

lemma reflection_sq : reflection * reflection = 1 := by
  ext v : 1
  change reflection (reflection v) = v
  apply GaugeAlgebra.ext_pr
  · simp [pr_reflection]
  · simp [last_reflection]

lemma commute_reflection {g : CoveringGaugeGroup} {a : A} (h : IsAdjointAction g a) :
    Commute reflection a := by
  apply ContinuousLinearMap.ext; intro v
  change reflection (a v) = a (reflection v)
  apply GaugeAlgebra.ext_pr
  · simp [pr_reflection, h.pr]
  · simp [last_reflection, h.last]

def embed (i : Fin 3) : ℍ →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => GaugeAlgebra.circle q.re + GaugeAlgebra.incl i (ImaginaryQuaternion.im q)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add, -smul_eq_mul] }

private lemma embed_def (i : Fin 3) (q) :
    embed i q = GaugeAlgebra.circle q.re + GaugeAlgebra.incl i (ImaginaryQuaternion.im q) := rfl

def proj (i : Fin 3) : GaugeAlgebra →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (GaugeAlgebra.last v : ℍ) + ImaginaryQuaternion.quat (GaugeAlgebra.pr i v)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add, Quaternion.coe_mul_eq_smul] }

private lemma proj_def (i : Fin 3) (v) :
    proj i v = (GaugeAlgebra.last v : ℍ) + ImaginaryQuaternion.quat (GaugeAlgebra.pr i v) := rfl

private lemma proj_embed (i : Fin 3) (q) : proj i (embed i q) = q := by
  simp [proj_def, embed_def]

private lemma proj_ext {i : Fin 3} {v w : GaugeAlgebra} (he : proj i v = proj i w)
    (hne : ∀ j, j ≠ i → GaugeAlgebra.pr j v = GaugeAlgebra.pr j w) : v = w := by
  simp only [proj_def] at he
  have hl : GaugeAlgebra.last v = GaugeAlgebra.last w := by simpa using congrArg (fun q : ℍ => q.re) he
  rw [hl, add_right_inj] at he
  refine GaugeAlgebra.ext_pr (fun j => ?_) hl
  obtain rfl | h := eq_or_ne j i
  · exact ImaginaryQuaternion.quat_injective he
  · exact hne j h

private lemma proj_reflection (i : Fin 3) (v) :
    proj i (reflection v) = star (proj i v) := by
  simp [proj_def, pr_reflection, last_reflection]

private lemma proj_ad {g : CoveringGaugeGroup} {a : A} (h : IsAdjointAction g a) (i : Fin 3) (v) :
    proj i (a v) = (CoveringGaugeGroup.pr i g : ℍ) * proj i v * star (CoveringGaugeGroup.pr i g : ℍ) := by
  rw [proj_def, proj_def, h.last, h.pr, Sp1.quat_ad, mul_add, add_mul,
    ← Quaternion.coe_commutes, mul_assoc (GaugeAlgebra.last v : ℍ), Sp1.mul_star, mul_one]

@[expose] def left (i : Fin 3) (g : CoveringGaugeGroup) : A :=
  1 + embed i ∘L (ContinuousLinearMap.mul ℝ ℍ (CoveringGaugeGroup.pr i g) - 1) ∘L proj i

private lemma left_def (i : Fin 3) (g : CoveringGaugeGroup) (v) :
    left i g v = v + embed i ((CoveringGaugeGroup.pr i g : ℍ) * proj i v - proj i v) := rfl

lemma left_one (i : Fin 3) : left i 1 = 1 := by
  ext v : 1
  simp [left_def]

private lemma proj_left (i : Fin 3) (g : CoveringGaugeGroup) (v) :
    proj i (left i g v) = (CoveringGaugeGroup.pr i g : ℍ) * proj i v := by
  rw [left_def, map_add, proj_embed, add_comm, sub_add_cancel]

private lemma pr_left {i j : Fin 3} (h : j ≠ i) (g : CoveringGaugeGroup) (v) :
    GaugeAlgebra.pr j (left i g v) = GaugeAlgebra.pr j v := by
  rw [left_def, embed_def]
  simp [h]

lemma left_cert {i : Fin 3} {g : CoveringGaugeGroup} {a : A}
    (h : IsAdjointAction (nodeFactor i g) a) :
    left i g * reflection * left i g = a * reflection := by
  ext v : 1
  change left i g (reflection (left i g v)) = a (reflection v)
  apply proj_ext (i := i)
  · rw [proj_left, proj_reflection, proj_left, proj_ad h, proj_reflection, pr_nodeFactor, ite_eq_left rfl,
      star_mul, mul_assoc]
  · intro j hj
    simp [pr_left hj, pr_reflection, h.pr, pr_nodeFactor, hj]

end Adjoint

end
end Yamabe.Index.GaugeSign

end OAI

namespace OAI

/-!
# Pointwise factorization of the gauge action

Factor the action on each summand using the adjoint representation and the two
copies of the matter representation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

open Adjoint

/-- Adjoint formula at combined elements. -/
@[expose] def FiberAdjointFormula : Prop :=
  ∀ (s : Spin4) (g : CoveringGaugeGroup), IsAdjointAction g (fiberAction (SpinGaugeGroup.proj (s, GaugeGroup.proj g))).1

def nodeHalfAction (i : Fin 3) (g : CoveringGaugeGroup) : SymbolAction :=
  (left i g, positiveRestriction (J i) (ρ (nodeFactor i g)))

def conjugatingAction (g : CoveringGaugeGroup) : SymbolAction := (reflection, ρ g)

lemma H_one (i : Fin 3) : nodeHalfAction i 1 = 1 := by
  rw [nodeHalfAction, left_one, nodeFactor_one, map_one, positiveRestriction_one]
  rfl

lemma H_comm (i : Fin 3) (g : CoveringGaugeGroup) (q : ℍ) : Commute (nodeHalfAction i g).2
    (Spinor.scalar q) :=
  commute_positiveRestriction (J_comm i q) (ρ_comm _ _)

lemma key_comm (g : CoveringGaugeGroup) (q : ℍ) : Commute (conjugatingAction g).2 (Spinor.scalar q) :=
  ρ_comm _ _

lemma key_mul_inv (g : CoveringGaugeGroup) : conjugatingAction g * conjugatingAction g⁻¹ = 1 := by
  refine Prod.ext reflection_sq ?_
  change ρ g * ρ g⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

lemma key_inv_mul (g : CoveringGaugeGroup) : conjugatingAction g⁻¹ * conjugatingAction g = 1 := by
  simpa only [inv_inv] using key_mul_inv g⁻¹

lemma key_one_comm (had : FiberAdjointFormula) (k : SpinGaugeGroup) : Commute
    (conjugatingAction 1) (fiberAction k) := by
  obtain ⟨⟨s, g⟩, rfl⟩ := SpinGaugeGroup.proj_surjective k
  obtain ⟨g, rfl⟩ := GaugeGroup.proj_surjective g
  rw [conjugatingAction, map_one]
  exact Prod.ext (commute_reflection (had s g)).eq (Commute.one_left _).eq

private lemma fiberAction_snd (g : CoveringGaugeGroup) :
    (fiberAction (SpinGaugeGroup.gauge (GaugeGroup.proj g))).2 = ρ g := by
  change (SpinGaugeGroup.pos _).toContinuousLinearMap = _
  rw [SpinGaugeGroup.pos_gauge, Spinor.gauge_proj, Spinor.gaugeLift_eq]
  rfl

lemma H_cert (had : FiberAdjointFormula) (i : Fin 3) (g a : CoveringGaugeGroup)
    (ha : g ≠ 1 → a = K i) :
    nodeHalfAction i g * conjugatingAction a * nodeHalfAction i g = fiberAction (SpinGaugeGroup.gauge (GaugeGroup.proj (nodeFactor i g))) * conjugatingAction a := by
  obtain rfl | h := eq_or_ne g 1
  · simp [H_one, nodeFactor_one]
  rw [ha h]
  apply Prod.ext
  · rw [← SpinGaugeGroup.proj_inr]
    exact left_cert (had _ _)
  · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, fiberAction_snd]
    exact positiveRestriction_cert (J_sq i) (KJ i) (J_commute i g) ((K_commute i g).map ρ)

lemma smooth_nodeFactor (i : Fin 3) : Smooth ⊤ (nodeFactor i) := by
  have hd : Smooth ⊤ (fun g => if i = 2 then CoveringGaugeGroup.last g else 1) := by
    split_ifs
    · exact CoveringGaugeGroup.smooth_last
    · exact smooth_const
  exact ((CoveringGaugeGroup.smooth_incl i).comp (CoveringGaugeGroup.smooth_pr i)).gmul (CoveringGaugeGroup.smooth_circle.comp hd)

private lemma smooth_ρ : Smooth ⊤ ρ := by
  have h := Spinor.gaugeLift.smooth.cle_coe
  simp only [Spinor.gaugeLift_eq] at h
  exact h

lemma smooth_key : Smooth ⊤ conjugatingAction := smooth_const.prodMk smooth_ρ

lemma smooth_H (i : Fin 3) : Smooth ⊤ (nodeHalfAction i) := by
  have hl : Smooth ⊤ (left i) := by
    have h := (Smooth.of_contDiff (ContinuousLinearMap.mul ℝ ℍ).contDiff).comp
      (Sp1.smooth_coe.comp (CoveringGaugeGroup.smooth_pr i))
    exact smooth_const.add (smooth_const.clm_comp ((h.sub smooth_const).clm_comp smooth_const))
  exact hl.prodMk (smooth_const.add (((smooth_ρ.comp (smooth_nodeFactor i)).sub smooth_const).clm_comp smooth_const))

end
end Yamabe.Index.GaugeSign

end OAI
