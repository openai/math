module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Funding
import OAI.Analysis.Langlands.Energy.Control

/-! A based ribbon can be read with constant cost. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Analysis.Langlands.Energy FundamentalCurve TimeGroup LieQuotient Angular _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}
  {h : q ≤ c.q} {r : Ribbon c.sky}

public theorem badge (hr : Based h r) :
    ∃ f : TimeGroup q.G → Prop,
      Reads (f ∘ TimeGroup.map (projOfLE h)) r ∧ Control f 0 := by
  let p := projOfLE h
  let U := p '' r.carrier
  have hu {k} : p k ∈ U ↔ k ∈ r.carrier := by
    refine ⟨?_, fun h ↦ ⟨k, h, rfl⟩⟩
    rintro ⟨j,hj,e⟩
    have hm := hr (j⁻¹ * k) (by rw [map_mul, map_inv, show projOfLE h j = projOfLE h k from e,
      inv_mul_cancel])
    simpa using (r.mul_mem_iff hj).mpr hm
  have hq : IsQuotientMap p :=
    p.continuous.isClosedMap.isQuotientMap p.continuous (projOfLE_surjective h)
  have hc : IsClopen U := by
    rw [← hq.isClopen_preimage, show p ⁻¹' U = r.carrier from Set.ext (fun _ ↦ hu)]
    exact r.clopen
  refine ⟨_, ?_, Control.of_clopen hc⟩
  exact fun z w e ↦ hu.symm.trans ((Iff.of_eq e).trans hu)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
