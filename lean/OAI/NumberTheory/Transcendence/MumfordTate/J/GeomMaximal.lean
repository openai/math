module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.HodgeGeo
public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
import OAI.NumberTheory.Transcendence.Groups.Root.Descent
import OAI.NumberTheory.Transcendence.MumfordTate.J.Integral

/-!
# Geometric maximality for any maximal Hodge cover

Using `MaximalCoverTheory`, there is a cover defined over ℚ with the
geometric universal property. So any maximal Hodge cover also has that
property.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Set

lemma exists_geo [TorusTheory] [MaximalCoverTheory]
    {n : Type} [DecidableEq n] [Fintype n]
    {H : Subgroup (GL n ℂ)} {μ : ℂˣ →* GL n ℂ}
    (hμ : Regular μ) (h : zSubgroupClosureOver ℚ (range μ) = H) :
    ∃ (k : ℕ) (D : Subgroup (GL (Fin k) ℂ)) (π : D →* GL n ℂ),
      GeoHodge H μ π := by
  have hs : ZClosed (H : Set (GL n ℂ)) := h ▸ zClosed_zSubgroupClosureOver ..
  have hr : DefinedOver ℚ (H : Set (GL n ℂ)) := h ▸ definedOver_zSubgroupClosureOver _ _
  obtain ⟨G,hG,-⟩ := Model.exists_integral hs hr
  obtain ⟨g,hg,hq⟩ := Root.conj_cochar_descent hs (hr.of_rat qbar) μ hμ
    (fun t => h ▸ subset_zSubgroupClosureOver ℚ _ ⟨_,rfl⟩)
  obtain ⟨a,ha⟩ := Cochar.exists_base qbar ((MulAut.conj g).toMonoidHom.comp μ)
    ((regular_mulAut_conj _).comp hμ) hq
  have he : ∃ x ∈ G.pts ℂ, ∀ t, μ t = x * (a.base ℂ).hom t * x⁻¹ :=
    ⟨g⁻¹, by rw [hG]; exact H.inv_mem hg, by simp [ha,mul_assoc]⟩
  have hgen : Generating G a :=
    Generating.of_zSubgroupClosureOver μ (by rw [h,hG]) he
  obtain ⟨c,hc,-⟩ := MaximalCoverTheory.exists_maximal hgen
  rw [show H = G.group ℂ from SetLike.coe_injective (hgen.isGroup.coe.trans hG).symm]
  exact ⟨_, _, _, hc.geo he⟩

theorem GeomMaximalTheory.assemblyStep
    [TorusTheory] [MaximalCoverTheory] : GeomMaximalTheory where
  geo hμ h := by
    obtain ⟨k,D,π,hπ⟩ := exists_geo hμ h
    exact fun h' => h'.geo_of hπ

end OAI.NumberTheory.Transcendence.MumfordTate.J
