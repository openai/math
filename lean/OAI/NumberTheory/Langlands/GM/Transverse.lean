module

public import OAI.NumberTheory.Langlands.GM.Align
public import OAI.NumberTheory.Langlands.GM.Rational
import OAI.NumberTheory.Langlands.GM.Uniform
import OAI.NumberTheory.Langlands.GM.GaugeAd

/-!
# Transverse rationality
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {G : Subgroup (Gl n ℂ)}

private theorem retraction (p : Placed G) (c : AlgebraicCut G) :
    ∃ a : M n ℂ →ₗ[ℂ] M n ℂ,
      (∀ X, Tangent G (a X)) ∧
      ∀ (d : Diff) (X : M n ℂ), ∀ g ∈ G, d.drift g = X - adG g X →
        d.mat g.val = a X * g.val - g.val * a X := by
  obtain ⟨J,_,_,s,P,cut,m,h⟩ := c
  obtain ⟨a,eq,ha,fix⟩ := p.project_ad ⟨_,_,_,s,cut⟩
  refine ⟨a,ha, fun d X g hg hd => ?_⟩
  have : Tangent G (d.drift g) := m.tangent cut (d.mat_fixed s h g (m.mul hg))
  rw [d.mat_val, ← fix _ this, hd, map_sub, eq g hg, adG_apply, sub_mul,mul_assoc _ g⁻¹.val,
    Units.inv_mul,mul_one]

theorem transverse (p : Placed G) (c : AlgebraicCut G)
    (conn : ∀ X, Tangent G X → uexp X ∈ idComp ℂ G) :
    Transverse G := by
  obtain ⟨B,b,st⟩ := c.stable
  obtain ⟨a,ha,h⟩ := retraction p c
  refine transverse_uniform (st.mono b.le_alg) p.closed ?_
  intro ι _ y hy z hz
  let S := {x : ι → M n ℂ | ∃ g ∈ idComp ℂ G,
    ∀ i, x i = (g * (z * y i * z⁻¹) * g⁻¹).val}
  have hs : S.Nonempty :=
    ⟨fun i => _,1,one_mem _,fun i => rfl⟩
  obtain ⟨x,⟨g,hg,e⟩,hx⟩ := gauge_ad (a.range.restrictScalars ℝ) S hs
    (by
      rintro x ⟨g,hg,e⟩ _ ⟨X,rfl⟩
      refine ⟨uexp (a X) * g,mul_mem (conn _ (ha X)) hg,fun i => ?_⟩
      simp only [e,adG_apply,mul_inv_rev,Units.val_mul,mul_assoc])
    (by
      rintro x ⟨g,hg,e⟩ d
      refine ⟨a (d.drift (g*z)), ⟨_,rfl⟩, fun i => ?_⟩
      have gm : g ∈ G := idComp_le hg
      rw [e]
      exact h d _ _ (mul_mem (mul_mem gm (hz i)) (inv_mem gm)) (by
        simpa [mul_assoc] using d.drift_conj (fun i' j => mem_alg.mp (hy i i' j)) (g*z)))
  exact ⟨g,hg,fun i j k => mem_alg.mpr (by rw [← e]; exact hx i j k)⟩

end OAI.NumberTheory.Langlands.GM
