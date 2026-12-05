module

public import OAI.Yamabe.Surgery.ToricCorner.FormsFrame
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
public import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Manifolds.Form.Pullback

namespace OAI

public section

namespace Yamabe.Surgery.ToricCorner
open Manifolds ProductGeometry

theorem smooth_momentum : Smooth ⊤ momentum := by
  apply smooth_pi.mpr
  intro i
  fin_cases i
  · exact smooth_fst.fst
  · exact smooth_snd.fst

theorem diff_momentum (z : Cyl × Cyl) (v : CornerTangent) :
    diff momentum z v = momentumComponent v := by
  funext i
  change ((ContinuousLinearMap.proj i).comp (diff momentum z)) v = _
  rw [← diff_pi_apply ((smooth_momentum z).of_le le_top)]
  fin_cases i
  · change diff (fun x : Cyl × Cyl => x.1.1) z v = _
    rw [diff_fst smoothAt_fst, diff_prod1]
    rfl
  · change diff (fun x : Cyl × Cyl => x.2.1) z v = _
    rw [diff_fst smoothAt_snd, diff_prod2]
    rfl

private theorem sd_copy {a : Alternating CornerTangent ℝ 1} {f : Cyl × Cyl → Cyl}
    {b : Form Cyl ℝ 1}
    (hb : (Bundle.forms 1 1).SmoothSection ⊤ b) (db : ∀ x, exteriorDerivative b x = 0)
    (hf : Smooth ⊤ f) (ha : ∀ z, Alternating.pull (diff f z) (b (f z)) = a) :
    (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => a) ∧
    (∀ z, exteriorDerivative (fun _ : Cyl × Cyl => a) z = 0) := by
  rw [← show pullForm f b = _ from funext ha]
  constructor
  · exact hb.pullForm (hf.of_le le_top)
  · intro z
    rw [exteriorDerivative_pullForm ((hb _).of_le le_top) ((hf _).of_le le_top)]
    change Alternating.pull _ (exteriorDerivative b _) = _
    rw [db]
    rfl

private theorem sd_dp₀ :
    (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dp₀) ∧
    (∀ z, exteriorDerivative (fun _ : Cyl × Cyl => dp₀) z = 0) :=
  sd_copy Cyl.vsm_dp Cyl.dr_dp smooth_fst fun z => by rw [diff_prod1]; rfl

theorem vsm_dp₀ : (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dp₀) := sd_dp₀.1

theorem dr_dp₀ (z : Cyl × Cyl) : exteriorDerivative (fun _ : Cyl × Cyl => dp₀) z = 0 := sd_dp₀.2 z

private theorem sd_dp₁ :
    (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dp₁) ∧
    (∀ z, exteriorDerivative (fun _ : Cyl × Cyl => dp₁) z = 0) :=
  sd_copy Cyl.vsm_dp Cyl.dr_dp smooth_snd fun z => by rw [diff_prod2]; rfl

theorem vsm_dp₁ : (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dp₁) := sd_dp₁.1

theorem dr_dp₁ (z : Cyl × Cyl) : exteriorDerivative (fun _ : Cyl × Cyl => dp₁) z = 0 := sd_dp₁.2 z

private theorem sd_dt₀ :
    (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dt₀) ∧
    (∀ z, exteriorDerivative (fun _ : Cyl × Cyl => dt₀) z = 0) :=
  sd_copy Cyl.vsm_dt Cyl.dr_dt smooth_fst fun z => by rw [diff_prod1]; rfl

theorem vsm_dt₀ : (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dt₀) := sd_dt₀.1

theorem dr_dt₀ (z : Cyl × Cyl) : exteriorDerivative (fun _ : Cyl × Cyl => dt₀) z = 0 := sd_dt₀.2 z

private theorem sd_dt₁ :
    (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dt₁) ∧
    (∀ z, exteriorDerivative (fun _ : Cyl × Cyl => dt₁) z = 0) :=
  sd_copy Cyl.vsm_dt Cyl.dr_dt smooth_snd fun z => by rw [diff_prod2]; rfl

theorem vsm_dt₁ : (Bundle.forms 1 1).SmoothSection ⊤ (fun _ : Cyl × Cyl => dt₁) := sd_dt₁.1

theorem dr_dt₁ (z : Cyl × Cyl) : exteriorDerivative (fun _ : Cyl × Cyl => dt₁) z = 0 := sd_dt₁.2 z

end Yamabe.Surgery.ToricCorner

end

end OAI
