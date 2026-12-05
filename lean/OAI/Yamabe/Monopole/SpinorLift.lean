module
public import OAI.Yamabe.Monopole.SpinorTensor
public import OAI.Yamabe.Monopole.GaugeSmooth
public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Smooth lifted-gauge and spin actions

`Spinor.gaugeLift` is unitary and commutes with quaternionic scalars;
`Spinor.spin` is isometric over the reals.
-/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds
open scoped Quaternion ComplexConjugate

private theorem smooth_of {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    {r : G →* (Spinor ≃L[ℝ] Spinor)}
    (h : Smooth ⊤ (fun g => (r g).toContinuousLinearMap)) : Smooth ⊤ r := by
  apply (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
  refine h.prodMk ?_
  change Smooth ⊤ (fun g => ((r g)⁻¹).toContinuousLinearMap)
  simp_rw [← map_inv]
  exact h.comp SmoothGroup.smooth_inv

private theorem smooth_embed : Smooth ⊤ embed := by
  have p (i : Fin 3) : Smooth ⊤ (fun g => (CoveringGaugeGroup.pr i g : ℍ)) :=
    Sp1.smooth_coe.comp (CoveringGaugeGroup.prG i).smooth
  exact (p 0).prodMk ((p 1).prodMk ((p 2).prodMk
    (Sp1.smooth_coe.comp (Sp1.smooth_diag.comp CoveringGaugeGroup.lastG.smooth))))

/-- The lifted gauge action. -/
def gaugeLift : CoveringGaugeGroup →G (Spinor ≃L[ℝ] Spinor) :=
  ⟨gaugeLift0, smooth_of (by simp_rw [← ambient_embed]; exact (Smooth.of_contDiff smooth_ambient).comp smooth_embed)⟩

theorem gaugeLift_eq (g : CoveringGaugeGroup) : gaugeLift g = gaugeLift0 g := by rfl

private def spin0 : Sp1 →* (Spinor ≃L[ℝ] Spinor) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ Spinor).toMonoidHom.comp
    (scalar.toMonoidHom.comp Sp1.coeHom).toHomUnits

/-- Unit-quaternion scalar action. -/
def spin : Sp1 →G (Spinor ≃L[ℝ] Spinor) :=
  ⟨spin0, smooth_of ((Smooth.of_contDiff scalar.toLinearMap.toContinuousLinearMap.contDiff).comp
    Sp1.smooth_coe)⟩

theorem spin_def (g : Sp1) (v : Spinor) : spin g v = scalar (g : ℍ) v := by rfl

theorem spin_diag (z : Circle) (v : Spinor) :
    spin (Sp1.diag z) v = (z : ℂ) • v := by simp [spin_def]

theorem spin_neg (g : Sp1) (v : Spinor) : spin (-g) v = -spin g v := by simp [spin_def]

theorem spin_j (v : Spinor) : spin Sp1.j v = j v := by
  rw [spin_def, scalar_def]
  change (Sp1.j.a) • v + (Sp1.j.b) • j v = _
  simp

@[simp] theorem inner_spin (g : Sp1) (v w : Spinor) :
    inner ℝ (spin g v) (spin g w) = inner ℝ v w := by simp [spin_def]

@[simp] theorem norm_spin (g : Sp1) (v : Spinor) : ‖spin g v‖ = ‖v‖ := by simp [spin_def]

theorem spin_tri (g : Sp1) (v : Spinor) : spin g (tri v) = tri (spin g v) := by simp [spin_def]

theorem spin_charged (g : Sp1) (v : Spinor) :
    spin g (charged v) = charged (spin g v) := by simp [spin_def]

theorem gaugeLift_smul (g : CoveringGaugeGroup) (z : ℂ) (v : Spinor) :
    gaugeLift g (z • v) = z • gaugeLift g v := gaugeLift0_smul ..

theorem gaugeLift_j (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift g (j v) = j (gaugeLift g v) := gaugeLift0_j ..

theorem gaugeLift_scalar (g : CoveringGaugeGroup) (q : ℍ) (v : Spinor) :
    gaugeLift g (scalar q v) = scalar q (gaugeLift g v) := by
  simp [scalar_def, gaugeLift_smul, gaugeLift_j]

theorem gaugeLift_spin (g : CoveringGaugeGroup) (p : Sp1) (v : Spinor) :
    gaugeLift g (spin p v) = spin p (gaugeLift g v) := by
  rw [spin_def, spin_def, gaugeLift_scalar]

@[simp] theorem inner_gaugeLift (g : CoveringGaugeGroup) (v w : Spinor) :
    inner ℂ (gaugeLift g v) (gaugeLift g w) = inner ℂ v w := inner_gaugeLift0 ..

@[simp] theorem real_inner_gaugeLift (g : CoveringGaugeGroup) (v w : Spinor) :
    inner ℝ (gaugeLift g v) (gaugeLift g w) = inner ℝ v w := by
  rw [real_inner_eq, inner_gaugeLift, real_inner_eq]

@[simp] theorem norm_gaugeLift (g : CoveringGaugeGroup) (v : Spinor) :
    ‖gaugeLift g v‖ = ‖v‖ := norm_gaugeLift0 ..

@[simp] theorem omega_gaugeLift (g : CoveringGaugeGroup) (v w : Spinor) :
    omega (gaugeLift g v) (gaugeLift g w) = omega v w := by
  rw [omega_def, ← gaugeLift_j, inner_gaugeLift, omega_def]

theorem continuous_gaugeLift_apply (v : Spinor) : Continuous (fun g => gaugeLift g v) :=
  continuous_gaugeLift0_apply v

open CoveringGaugeGroup (pr last)

theorem gaugeLift_inl (g : CoveringGaugeGroup) (v : Spinor) (a b c) :
    gaugeLift g v (.inl (a,b,c)) = ∑ i, ∑ j, ∑ k,
      Sp1.mat (pr 0 g) a i * Sp1.mat (pr 1 g) b j * Sp1.mat (pr 2 g) c k * v (.inl (i,j,k)) :=
  gaugeLift0_inl ..

theorem gaugeLift_inr (g : CoveringGaugeGroup) (v : Spinor) (a b d) :
    gaugeLift g v (.inr (a,b,d)) = ∑ i, ∑ j,
      Sp1.mat (pr 0 g) a i * square (Sp1.mat (pr 1 g)) b j * diagEntry (last g) d *
        v (.inr (i,j,d)) :=
  gaugeLift0_inr ..

theorem gaugeLift_tri (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift g (tri v) = tri (gaugeLift g v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl]
  · simp [-Fin.sum_univ_two, gaugeLift_inr]

theorem gaugeLift_charged (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift g (charged v) = charged (gaugeLift g v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl]
  · simp [-Fin.sum_univ_two, gaugeLift_inr]

theorem gaugeLift_plus (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift g (plus v) = plus (gaugeLift g v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl]
  · fin_cases d <;> simp [-Fin.sum_univ_two, gaugeLift_inr]

theorem gaugeLift_minus (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift g (minus v) = minus (gaugeLift g v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl]
  · fin_cases d <;> simp [-Fin.sum_univ_two, gaugeLift_inr]

theorem gaugeLift_circle (z : Circle) (v : Spinor) :
    gaugeLift (CoveringGaugeGroup.circle z) v = tri v + (z : ℂ) • plus v + conj (z : ℂ) • minus v := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl, Matrix.one_apply]
  · fin_cases d <;> simp [-Fin.sum_univ_two, gaugeLift_inr, Matrix.one_apply, diagEntry]

theorem gaugeLift_C_charged (p : Sp1) (v : Spinor) :
    gaugeLift (CoveringGaugeGroup.incl 2 p) (charged v) = charged v := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [-Fin.sum_univ_two, gaugeLift_inl]
  · fin_cases d <;> simp [-Fin.sum_univ_two, gaugeLift_inr, Matrix.one_apply, diagEntry]

end Yamabe.Monopole.Spinor

end

end OAI
