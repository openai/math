module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Compare
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# A compactness lemma

For a connected reductive ℚ-group H, consider integral matrices
lying modulo the derived group in a compact set. They send a rational
Chevalley tensor for the derived group to just finitely many vectors.
Thus they virtually belong to the derived group.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Matrix Groups
open scoped commutatorElement Matrix.Norms.Elementwise

variable {n : Type} [Fintype n] [DecidableEq n]
  {H : Subgroup (GL n ℂ)}

public lemma QRed.perfect_der (d : QRed H) :
    ⁅H,H⁆ ≤ ⁅⁅H,H⁆, ⁅H,H⁆⁆ := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  obtain ⟨z,hz,a,ha,rfl⟩ := d.mul_center hg
  have ha' := H.commutator_le_self ha
  rw [← (mem_subgroupCenter.mp hz).2 _ ha', commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_mul_comm.mpr ((mem_subgroupCenter.mp hz).2 h hh).symm,
    mul_one, mul_inv_cancel, one_mul]
  obtain ⟨w,hw,b,hb,rfl⟩ := d.mul_center hh
  rw [← (mem_subgroupCenter.mp hw).2 _ (H.commutator_le_self hb),
    commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr ((mem_subgroupCenter.mp hw).2 a ha'),
    mul_one, mul_inv_cancel_right]
  exact Subgroup.commutator_mem_commutator ha hb

private lemma der_tensor (d : QRed H) :
    ∃ (e : TensorExpr) (v : e.idx n → ℂ),
      IsRationalPoint ℚ v ∧ ∀ g, g ∈ ⁅H,H⁆ ↔ (e.eval g).val *ᵥ v = v := by
  have := assemblyStepChevalley
  obtain ⟨e,v,hv,-,he⟩ := Chevalley.line _ _ d.der.closed d.der.rational
  refine ⟨e,v,hv, fun g => ⟨?_,fun h => (he g).mpr (by rw [h]; simp)⟩⟩
  suffices h : ⁅H,H⁆ ≤ (MulAction.stabilizer _ v).comap e.eval from fun hg => h hg
  refine d.perfect_der.trans (Subgroup.commutator_le.mpr (fun a ha b hb => ?_))
  have hsym : (e.eval (a⁻¹ * b⁻¹)).val *ᵥ v = (e.eval (b⁻¹ * a⁻¹)).val *ᵥ v := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((he _).mp (inv_mem ha))
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp ((he _).mp (inv_mem hb))
    simp only [map_mul, Units.val_mul, ← mulVec_mulVec, ← hc, ← hd, mulVec_smul]
    rw [smul_comm]
  change (e.eval ⁅a,b⁆).val *ᵥ v = v
  rw [commutatorElement_def, mul_assoc (a*b), map_mul, Units.val_mul, ← mulVec_mulVec, hsym,
    mulVec_mulVec, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev, mul_inv_cancel,
    map_one, Units.val_one, one_mulVec]

private lemma finite_coord {X : Type} (x : X → GL n ℂ)
    (hx : ∀ t, x t ∈ (GeneralLinearGroup.map (algebraMap ℤ ℂ)).range)
    {f : GL n ℂ → ℂ} (hf : Regular f) (hr : EquivariantOver ℚ f)
    {K : Set ℂ} (hc : IsCompact K) (hk : ∀ t, f (x t) ∈ K) :
    (Set.range (f ∘ x)).Finite := by
  let U : Subgroup (GL n ℂ) := ⊤
  obtain ⟨d,hd⟩ := exists_denom_of_rcoords (G := U) definedOver_subgroup_top
    ⟨_, (hf.comp regular_subtype_val).mem_rcoords (hr.restrict U)⟩
  let M := ((d.val : ℂ) * ·) '' K
  have hm : ((Int.cast : ℤ → ℂ) ⁻¹' M).Finite :=
    (Complex.isClosedEmbedding_intCast.isCompact_preimage
      (hc.image (continuous_const.mul continuous_id))).finite_of_discrete
  refine (hm.image (fun z : ℤ => (z : ℂ) / d.val)).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a : ℂ) = d.val * f (x t) :=
    Subring.mem_bot.mp (hd ⟨x t,trivial⟩ (hx t))
  have dne : (d.val : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.prop)
  exact ⟨a, ⟨_,hk t,ha.symm⟩, by beta_reduce; rw [ha,mul_div_cancel_left₀ _ dne]; rfl⟩

public lemma QRed.vle_der (d : QRed H) (Γ : Subgroup (GL n ℂ))
    (hint : ∀ x ∈ Γ, x ∈ (GeneralLinearGroup.map (algebraMap ℤ ℂ)).range)
    {K} (hc : IsCompact K) (hk : ∀ x ∈ Γ, ∃ b ∈ ⁅H,H⁆, x * b ∈ K) :
    VLe Γ ⁅H,H⁆ := by
  obtain ⟨e,v,hv,he⟩ := der_tensor d
  let f (x : GL n ℂ) := e.eval x • v
  have hf : Regular f := e.regular_eval.smul regular_const
  have hr : EquivariantOver ℚ f := by
    intro σ h x
    unfold f
    rw [twist_gl_smul, hv σ h, e.equivariant_eval ℚ σ h]
  have hk' (x : Γ) : f x.val ∈ f '' K := by
    obtain ⟨b,hb,hx⟩ := hk x.val x.prop
    have hb' : e.eval b • v = v := (he b).mp hb
    exact ⟨_, hx, by unfold f; rw [map_mul, mul_smul, hb']⟩
  have hi (i) : (Set.range fun x : Γ => f x.val i).Finite := by
    refine finite_coord _ (fun x : Γ => hint _ x.prop) (hf.apply i) ?_
      ((hc.image hf.continuous_euclidean).image (continuous_apply i))
      (fun x => ⟨_,hk' x,rfl⟩)
    exact fun σ h x => congrFun (hr σ h x) i
  apply VLe.of_finite_range (fun x => f x.val)
  · exact (Set.Finite.pi' hi).subset (by rintro _ ⟨x,rfl⟩ i; exact ⟨x,rfl⟩)
  · intro x y h
    apply (he _).mpr
    change e.eval (x.val⁻¹ * y.val) • v = v
    unfold f at h
    rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]

end OAI.NumberTheory.Transcendence.MixedTate.Jets
