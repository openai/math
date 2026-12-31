module

public import OAI.NumberTheory.Langlands.LatticeModifications.Warp.Quadratic
public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import Mathlib.LinearAlgebra.Determinant

/-!
# Changing coordinates on a cube chart
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Warp

open Set Filter Topology

abbrev Box (d : ℕ) := Fin d → ℝ

/-- Volume-normalized smooth map germ fixing zero. -/
structure Arrow (d : ℕ) where
  f : Box d → Box d
  zero : f 0 = 0
  smooth : ContDiffAt ℝ 2 f 0
  L : Box d ≃L[ℝ] Box d
  deriv : HasFDerivAt f (L : Box d →L[ℝ] Box d) 0
  det : |LinearMap.det L.toLinearMap| = 1

/-- Such a map with global continuous extension and chosen inverse germ. -/
structure Lens (d : ℕ) where
  forward : Arrow d
  back : Arrow d
  cont : Continuous forward.f
  undo : ∀ᶠ x in 𝓝 0, back.f (forward.f x) = x
  redo : ∀ᶠ x in 𝓝 0, forward.f (back.f x) = x

variable {d : ℕ} {H : Type}

lemma Arrow.lim (a : Arrow d) : Tendsto a.f (𝓝 0) (𝓝 0) := by
  simpa [a.zero] using a.deriv.continuousAt.tendsto

lemma Arrow.estimate (a : Arrow d) :
    ∃ K > 0, ∀ᶠ x in 𝓝 0, ‖a.f x - a.L x‖ ≤ K * ‖x‖ ^ 2 := by
  simpa [a.deriv.fderiv] using square a.smooth a.zero

namespace Lens

variable (p : Lens d) (D : CubeChart H d)

def chart : CubeChart H d :=
  { D with
    coord := p.forward.f ∘ D.coord
    atPt := D.atPt ∘ p.back.f }

lemma coercive :
    ∃ K > 0, ∀ᶠ x in 𝓝 0, ‖x‖ ≤ K * ‖p.forward.f x‖ := by
  obtain ⟨K,h,e⟩ := lip p.back.smooth
  refine ⟨K,h,?_⟩
  filter_upwards [p.undo, (p.forward.lim.prodMk_nhds tendsto_const_nhds).eventually e]
    with x h k
  simpa [h,p.back.zero] using k

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {D}

lemma chart_local (h : D.Local) : (p.chart D).Local where
  coord_one := by simp [chart, h.coord_one, p.forward.zero]
  forward := p.cont.comp h.forward
  backward := by
    filter_upwards [p.back.smooth.eventually (by decide), p.back.lim.eventually h.backward]
      with x u v using v.comp u.continuousAt
  near := by
    filter_upwards [h.near, h.tendsto_coord.eventually p.undo] with g u v
    simpa [chart,v] using u
  exact := by
    filter_upwards [p.back.lim.eventually h.exact, p.redo] with x u v
    simpa [chart,u] using v
  mul := by
    obtain ⟨K,hK,s⟩ := p.coercive
    obtain ⟨A,hA,u⟩ := defect p.forward.smooth p.forward.zero
    obtain ⟨B,hB,v⟩ := h.mul
    obtain ⟨C,hC,w⟩ := lip p.forward.smooth
    refine ⟨(A+C*B)*K*K, by positivity, ?_⟩
    have tm : Tendsto (fun z : H × H => z.1*z.2) (𝓝 (1,1)) (𝓝 1) := by
      simpa using continuous_mul.tendsto ((1:H),1)
    have t := h.tendsto_coord
    have tx := t.comp (continuous_fst.tendsto (1,(1:H)))
    have ty := t.comp (continuous_snd.tendsto ((1:H),1))
    have ts := tx.add ty
    rw [add_zero] at ts
    filter_upwards [tx.eventually s, ty.eventually s, (tx.prodMk_nhds ty).eventually u, v,
      ((t.comp tm).prodMk_nhds ts).eventually w] with z sx sy f g e
    let x := D.coord z.1
    let y := D.coord z.2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.forward.f (x+y)) _).trans ?_
    refine (add_le_add (e.trans (mul_le_mul_of_nonneg_left g hC.le)) f).trans ?_
    calc
      _ = (A+C*B)*‖x‖*‖y‖ := by dsimp [Function.comp,x,y]; ring
      _ ≤ (A+C*B)*(K*‖p.forward.f x‖)*(K*‖p.forward.f y‖) := by
        gcongr
        · exact sx
        · exact sy
      _ = _ := by dsimp [chart,Function.comp,x,y]; ring

end Lens

end OAI.NumberTheory.Langlands.LatticeModifications.Warp
