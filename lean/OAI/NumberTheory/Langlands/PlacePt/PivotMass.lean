module

public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Displacement

/-! Exact mass of the contact at a good-prime displacement. -/

public section

namespace OAI.NumberTheory.Langlands.PlacePt

open _root_.Filter _root_.MeasureTheory Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
variable [HasContact K] [ContactMarginal K]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable {q : K →ₜ* G} {p : FinPlace ℚ} {x : PlacePt K}

theorem atom_displacement (hg : goodPrime K p {k | q k = 1}) (hx : x.rational = p) :
    x.contactOn q {(Multiplicative.ofAdd (Real.log p.q), q x.displacement)}
      = ENNReal.ofReal (Real.log p.q) := by
  let L := Real.log p.q
  let F := fun z : TimeGroup G => z.1.toAdd
  have hL : 0 < L := Real.log_pos (by exact_mod_cast p.one_lt_q)
  have hf : Measurable F := by unfold F; fun_prop
  have h : x.contactOn q (F ⁻¹' {L}) = ENNReal.ofReal L := by
    have hμ : ((x.contactOn q).map F).restrict (Ioi 0) = TimeGroup.positiveMarginal L := by
      rw [x.marginalOn, hx]; rfl
    have hgrid : L ∈ TimeGroup.grid L := by rw [TimeGroup.grid, ite_eq_right hL.ne']; exact ⟨1, by simp⟩
    have h' := congrArg (fun μ : Measure ℝ => μ {L}) hμ
    simpa [TimeGroup.positiveMarginal_pos hL, hgrid, hL, Measure.map_apply hf] using h'
  refine (measure_congr ?_).trans h
  filter_upwards [(x.good_contactOn q).ae_mem] with z hz
  apply propext
  constructor
  · rintro rfl
    rfl
  · rcases hz with ⟨⟨t,k⟩,hz,rfl⟩
    intro h'
    change t = Multiplicative.ofAdd (Real.log p.q) at h'
    subst t
    exact Prod.ext rfl ((goodPrime.displacement_eq hg hx hz).symm)

theorem atom_displacement_inv (hg : goodPrime K p {k | q k = 1}) (hx : x.rational = p) :
    x.contactOn q {(Multiplicative.ofAdd (Real.log p.q), q x.displacement)⁻¹}
      = ENNReal.ofReal (Real.log p.q / p.q) := by
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log p.q), q x.displacement)
  have hz : z.scale = p.q := Real.exp_log (by exact_mod_cast p.q_pos)
  have e : (fun z : TimeGroup G => z⁻¹) ⁻¹' {z} = {z⁻¹} := by ext; simp
  rw [← e, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    (x.good_contactOn q).inv, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, hz, atom_displacement hg hx, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity)]

end OAI.NumberTheory.Langlands.PlacePt
