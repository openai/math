module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology

/-!
# Arena topology at a level
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws]

instance : L.ground.Top where
  nonempty := inferInstanceAs (Nonempty L.CompactPt)
  haus := inferInstanceAs (T2Space L.CompactPt)
  secondPt := inferInstanceAs (SecondCountableTopology L.CompactPt)
  cont := inferInstanceAs (ContinuousSMul L.Z L.CompactPt)
  open_orbit := CompactPt.isOpen_orbit
  compact_orbit := CompactPt.isCompact_orbit

instance : L.arena.Top where
  haus := inferInstanceAs (T2Space L.Pt)
  continuous_inc := CompactPt.continuous_pt
  inc_injective := CompactPt.pt_injective
  inc_smul _ _ := rfl
  escapes {x} hx C hc := by
    change L.Pt at x
    by_contra! h
    have ho : IsClosed (MulAction.orbit L.Z x) := by
      refine ⟨isOpen_iff_mem_nhds.mpr (fun y hy => ?_)⟩
      refine Filter.mem_of_superset ((L.open_ptOrbit _).mem_nhds (MulAction.mem_orbit_self ..)) ?_
      rintro _ ⟨z,rfl⟩ ⟨u,he⟩
      exact hy ⟨z⁻¹ * u, by beta_reduce at he ⊢; rw [mul_smul, he, inv_smul_smul]⟩
    exact ((wandering_iff (L := L) _).mp hx) (hc.of_isClosed_subset ho
      (by rintro _ ⟨z,rfl⟩; exact h z))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
