module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Loop
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
import OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn.Radial

/-! # A chord comparison -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Loop

open AlgebraicGeometry.Langlands
open Filter Topology Wall Berk

variable {G : Ground} {F : FieldOver G} {l r m p q a b : ℝ} (L : Loop F l m p q)

lemma chord (ha : 0 < a) (hb : 0 < b) (lr : l < r) (rm : r < m) (eq : a*l+b*r=0)
    (u : L.Spot → ℝ) (h : WPSHOn (Berk.inner F.K L.A) (fun z => -u z))
    {x y : ℝ}
    (hx : ∀ᶠ t in 𝓝 l, ∀ z, L.pos z = t → x ≤ u z)
    (hy : ∀ᶠ t in 𝓝 r, ∀ z, L.pos z = t → y ≤ u z) :
    a * x + b * y ≤ (a+b) * u L.z := by
  let t := b / (a+b)
  have hp := add_pos ha hb
  have e : t ∈ Set.Ioo 0 1 := ⟨div_pos hb hp,(div_lt_one hp).mpr (by linarith)⟩
  have p (z : L.Spot) t (h : ‖z L.g‖ = Real.exp (0-t)) : L.pos z = t := by
    rw [pos,h,Real.log_exp]; ring
  have c : (1-t)*x+t*y ≤ u L.z :=
    WPSHOn.radial (X := L.g.val) (d := 0)
      (h.mono (fun z s => by
        simp only [zero_sub] at s; exact L.inner z s.1 s.2)) lr rm
      ((hx.filter_mono nhdsWithin_le_nhds).mono (fun _ h z g => h z (p _ _ g)))
      ((hy.filter_mono nhdsWithin_le_nhds).mono (fun _ h z g => h z (p _ _ g))) e _
      (by
        rw [L.center,norm_one]
        refine Real.exp_zero.symm.trans (congrArg Real.exp ?_)
        unfold t; field_simp; linarith)
  unfold t at c; field_simp at c; linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Loop
