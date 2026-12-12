module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveraging

/-! # Averaging for normal subgroups
-/

@[expose] public section
noncomputable section

namespace Representation


variable {R G V : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)
  {N : Subgroup G}

lemma HasAvg.avg_comm [n : N.Normal]
    (h : HasAvg (ρ.comp N.subtype)) (g : G) (v : V) :
    ρ g (avgEnd (ρ.comp N.subtype) v) =
      avgEnd (ρ.comp N.subtype) (ρ g v) := by
  symm
  refine h.avgEnd_eq (fun x => ?_) (h.apply_avgEnd
    ((Coinvariants.mk (ρ.comp N.subtype)) ∘ₗ (ρ g)) (fun x y => ?_) v)
  · have m : g⁻¹ * x.val * g ∈ N := n.conj_mem' x.val x.2 g
    have := congrArg (ρ g) (h.self_avgEnd ⟨_,m⟩ v)
    change ρ g (ρ (g⁻¹ * x.val * g) _) = _ at this
    simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
      mul_inv_cancel, one_mul] using this
  · have m : g * x.val * g⁻¹ ∈ N := n.conj_mem x.val x.2 g
    simpa only [LinearMap.comp_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel_right] using
        Coinvariants.mk_self_apply (ρ.comp N.subtype) ⟨_,m⟩ (ρ g y)

end Representation
