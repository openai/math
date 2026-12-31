module

public import OAI.NumberTheory.Langlands.Plaques.Layers

/-!
# Uniform price estimates from invariant chips
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.Plaques

open Set MulOpposite

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {K : Subgroup J} {f : P.weights →ₗ[ℂ] ℂ}

open Filter Topology

variable [IsTopologicalGroup J] (co : IsCompact (K : Set J))

include co

private theorem finite_rep (w : P.weights) :
    ((fun j => P.rep j w) '' (K : Set J)).Finite := by
  have h (j) : ∀ᶠ k in 𝓝 j, P.rep k w = P.rep j w := by
    have t : Tendsto (fun k => j⁻¹ * k) (𝓝 j) (𝓝 1) := by
      simpa using! ((continuous_const (y := j⁻¹)).mul continuous_id).tendsto j
    filter_upwards [t.eventually (P.weights_smooth w.property)] with k e
    conv_lhs => rw [← mul_inv_cancel_left j k, map_mul]
    have : P.rep (j⁻¹ * k) w = w := Subtype.ext e
    rw [Module.End.mul_apply,this]
  obtain ⟨s,_,hs⟩ := co.elim_nhds_subcover _ (fun j _ => h j)
  refine (s.finite_toSet.image (fun j => P.rep j w)).subset ?_
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨a,ha,e⟩ := mem_iUnion₂.mp (hs hj)
  exact ⟨a,ha,Eq.symm e⟩

private theorem simple_bound {B : ℝ}
    (inv : ∀ j ∈ K, ∀ w, f (P.rep j w) = f w)
    (c : ∀ s (hs : s ∈ P.small), Fixed K s → ‖f (P.chip hs)‖ ≤ B)
    (w : P.weights) (sw : w.val ∈ P.simple) :
    ‖f w‖ ≤ 4 * B * ‖w‖ := by
  have pos := (norm_nonneg _).trans (c _ P.ring.empty_mem (fun _ _ => rfl))
  have h := finite_rep co w
  let s := h.toFinset
  have m (u) : u ∈ s ↔ ∃ j ∈ K, P.rep j w = u :=
    h.mem_toFinset
  have ne : s.Nonempty := ⟨_, (m _).mpr ⟨1,K.one_mem,rfl⟩⟩
  have mul (j k : J) (v : P.weights) :
      P.rep j (P.rep k v) = P.rep (j * k) v := by rw [map_mul]; rfl
  have maps j (hj : j ∈ K) u (hu : u ∈ s) : P.rep j u ∈ s := by
    obtain ⟨k,hk,rfl⟩ := (m _).mp hu
    exact (m _).mpr ⟨_,K.mul_mem hj hk,(mul ..).symm⟩
  let v := ∑ u ∈ s, u
  have simpV : v.val ∈ P.simple := by
    rw [show v.val = ∑ u ∈ s, u.val from Submodule.coe_sum _ _ _]
    refine P.simple.sum_mem ?_
    intro _ hu
    obtain ⟨j,_,rfl⟩ := (m _).mp hu
    exact P.act_simple j sw
  have fix j (hj : j ∈ K) : P.rep j v = v := by
    unfold v
    rw [map_sum]
    refine Finset.sum_bij' (fun u _ => P.rep j u) (fun u _ => P.rep j⁻¹ u)
      (maps j hj) (maps _ (K.inv_mem hj)) ?_ ?_ (fun _ _ => rfl) <;> simp [mul]
  have cost : f v = (s.card : ℂ) • f w := by
    unfold v
    rw [map_sum,Nat.cast_smul_eq_nsmul,← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro _ hu
    obtain ⟨j,hj,rfl⟩ := (m _).mp hu
    exact inv j hj _
  have norm : ‖v‖ ≤ s.card * ‖w‖ := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply norm_sum_le_of_le
    intro _ hu
    obtain ⟨j,_,rfl⟩ := (m _).mp hu
    exact norm_le (norm_nonneg _) (fun _ => norm_apply_le w.val _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ne.card_pos)
  calc
    s.card * ‖f w‖ = ‖f v‖ := by simp [cost]
    _ ≤ _ := (norm_simple_fixed c v simpV (fun j hj x =>
      congrArg (fun u : P.weights => u.val x) (fix j hj))).trans
      ((mul_le_mul_of_nonneg_left norm (by positivity)).trans_eq (by ring))

/-- If a continuous weight payment is invariant under a compact subgroup,
its norm is bounded by four times the bound on invariant chips. -/
theorem norm_via_fixed_chips {B : ℝ} (cf : Continuous f)
    (inv : ∀ j ∈ K, ∀ w, f (P.rep j w) = f w)
    (c : ∀ s (hs : s ∈ P.small), Fixed K s → ‖f (P.chip hs)‖ ≤ B)
    (w : P.weights) :
    ‖f w‖ ≤ 4 * B * ‖w‖ := by
  have closed : IsClosed {w | ‖f w‖ ≤ 4 * B * ‖w‖} :=
    isClosed_le cf.norm (continuous_const.mul continuous_norm)
  obtain ⟨s,cs,e⟩ := IsInducing.subtypeVal.isClosed_iff.mp closed
  have sub : (P.simple : Set (BFun D)) ⊆ s := fun x hx =>
    (Set.ext_iff.mp e ⟨x,P.simple_le_weights hx⟩).mpr
      (simple_bound co inv c _ hx)
  exact (Set.ext_iff.mp e w).mp (closure_minimal sub cs w.property.1)

end OAI.NumberTheory.Langlands.Plaques
