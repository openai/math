module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Guild
public import OAI.NumberTheory.Langlands.FieldSetup
public import OAI.NumberTheory.Langlands.Offset
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# A single Banach space of weights for every donor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap MGL Set Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def spa : Submodule ℂ C₀(AutoSpace S.n F, ℂ) where
  carrier := {f | ∀ g ∈ S.b, ∀ d, f (g • d) = f d}
  add_mem' hf hf' g hg d := congrArg₂ (·+·) (hf g hg d) (hf' g hg d)
  zero_mem' _ _ _ := rfl
  smul_mem' z _f hf g hg d := congrArg (z • ·) (hf g hg d)

abbrev Space := ↥S.spa


def evalC₀ (d : AutoSpace S.n F) : C₀(AutoSpace S.n F, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun f => by rw [one_mul]; exact f.toBCF.norm_coe_le_norm _

lemma isClosed_spa : IsClosed (S.spa : Set C₀(AutoSpace S.n F, ℂ)) := by
  change IsClosed {f : C₀(AutoSpace S.n F, ℂ) | ∀ g ∈ S.b, ∀ d,
    evalC₀ S (g • d) f = evalC₀ S d f}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (evalC₀ S _).continuous (evalC₀ S _).continuous

instance : CompleteSpace S.Space := (isClosed_spa S).isComplete.completeSpace_coe

namespace Space

variable {S}

lemma ext (f f' : S.Space) (h : ∀ d, f.val d = f'.val d) : f = f' :=
  Subtype.ext (DFunLike.ext _ _ h)

lemma norm_val_le (f : S.Space) (d) : ‖f.val d‖ ≤ ‖f‖ :=
  f.val.toBCF.norm_coe_le_norm d

lemma norm_le (f : S.Space) {c : ℝ} (hc : 0 ≤ c) : ‖f‖ ≤ c ↔ ∀ d, ‖f.val d‖ ≤ c :=
  BoundedContinuousFunction.norm_le (f := f.val.toBCF) hc

lemma dist_le (f f' : S.Space) {c : ℝ} (hc : 0 ≤ c) :
    dist f f' ≤ c ↔ ∀ d, dist (f.val d) (f'.val d) ≤ c :=

  BoundedContinuousFunction.dist_le (f := f.val.toBCF) (g := f'.val.toBCF) hc

def eval (S : FieldSetup F) (d : AutoSpace S.n F) : S.Space →L[ℂ] ℂ :=
  (evalC₀ S d).comp S.spa.subtypeL

lemma eval_apply (d) (f : S.Space) : eval S d f = f.val d := rfl

instance : SMul (Offset S.n F) S.Space where
  smul u f :=
    let h : AutoSpace S.n F ≃ₜ AutoSpace S.n F := .smul (Offset.adel u)⁻¹
    let w := f.val.comp h.toCocompactMap
    ⟨w, by
      intro g hg d
      have hc : Commute (Offset.adel u) g :=
        commute_ofArch u.val (S.b_le hg)
      change f.val ((Offset.adel u)⁻¹ • g • d) = _
      rw [← mul_smul, hc.inv_left.eq, mul_smul, f.prop g hg]
      rfl⟩

lemma smul_val (u : Offset S.n F) (f : S.Space) (d) :
    (u • f).val d = f.val ((Offset.adel u)⁻¹ • d) := rfl

instance : MulAction (Offset S.n F) S.Space where
  one_smul f := ext _ _ fun d => by rw [smul_val, map_one, inv_one, one_smul]
  mul_smul u v f := ext _ _ fun d => by
    rw [smul_val, smul_val, smul_val, map_mul, mul_inv_rev, mul_smul]


lemma norm_smul_le (u : Offset S.n F) (f : S.Space) : ‖u • f‖ ≤ ‖f‖ :=
  (norm_le _ (norm_nonneg f)).mpr fun d => by
    rw [smul_val]
    exact norm_val_le f _

def shift (u : Offset S.n F) : S.Space ≃ₗᵢ[ℂ] S.Space where
  toFun := (u • ·)
  invFun := (u⁻¹ • ·)
  left_inv := inv_smul_smul u
  right_inv := smul_inv_smul u
  map_add' _ _ := ext _ _ fun _ => rfl
  map_smul' _ _ := ext _ _ fun _ => rfl
  norm_map' f := le_antisymm (norm_smul_le u f)
    (show ‖f‖ ≤ ‖u • f‖ by simpa only [inv_smul_smul] using norm_smul_le u⁻¹ (u • f))

lemma shift_apply (u : Offset S.n F) (f : S.Space) : shift u f = u • f := rfl

def act (S : FieldSetup F) : Offset S.n F →* S.Space ≃ₗᵢ[ℂ] S.Space where
  toFun := shift
  map_one' := LinearIsometryEquiv.ext fun f => one_smul (Offset S.n F) f
  map_mul' u v := LinearIsometryEquiv.ext fun f => mul_smul u v f

lemma act_apply (u : Offset S.n F) (f : S.Space) : act S u f = u • f := rfl


lemma tends_smul (f : S.Space) :
    Tendsto (fun u : Offset S.n F => u • f) (𝓝 1) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK, hsmall⟩ := mem_cocompact.mp (f.val.zero_at_infty'
    (Metric.ball_mem_nhds _ (half_pos (half_pos hε))))
  have hc : ∀ᶠ u : Offset S.n F in 𝓝 1, ∀ d ∈ K,
      dist (f.val ((Offset.adel u)⁻¹ • d)) (f.val d) < ε/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro d _
    have : Continuous fun z : Offset S.n F × AutoSpace S.n F =>
        dist (f.val ((Offset.adel z.1)⁻¹ • z.2)) (f.val z.2) :=
      ((map_continuous f.val).comp
        ((Offset.continuous_adel.comp continuous_fst).inv.smul continuous_snd)).dist
        ((map_continuous f.val).comp continuous_snd)
    exact (this.tendsto (1, d)).eventually (gt_mem_nhds (by
      simpa only [map_one, inv_one, one_smul, dist_self] using half_pos hε))
  have ht : Tendsto (fun u : Offset S.n F => u⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using continuous_inv.tendsto (1 : Offset S.n F)
  filter_upwards [hc, ht.eventually hc] with u hu hu'
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (dist_le _ _ (half_pos hε).le).mpr
  intro d
  rw [smul_val]
  by_cases hd : d ∈ K
  · exact (hu d hd).le
  by_cases h : (Offset.adel u)⁻¹ • d ∈ K

  · rw [dist_comm]
    simpa only [map_inv, inv_inv, smul_inv_smul] using (hu' _ h).le
  refine (dist_triangle_right _ _ 0).trans ?_
  exact (add_lt_add (Metric.mem_ball.mp (hsmall h))
    (Metric.mem_ball.mp (hsmall hd))).le.trans (add_halves _).le

instance : ContinuousSMul (Offset S.n F) S.Space where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u,f⟩
    have ht : Tendsto (fun p : Offset S.n F × S.Space => u⁻¹ * p.1)
        (𝓝 (u,f)) (𝓝 1) := by
      simpa only [inv_mul_cancel] using ((continuous_fst.tendsto (u,f)).const_mul u⁻¹)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [
      Metric.tendsto_nhds.mp ((tends_smul f).comp ht) _ (half_pos hε),
      Metric.tendsto_nhds.mp (continuous_snd.tendsto (u,f)) _ (half_pos hε)
    ] with ⟨v,w⟩ hu hw
    change dist (v • w) (u • f) < ε
    refine lt_of_le_of_lt (dist_triangle _ (v • f) _) ?_
    refine lt_of_lt_of_le (add_lt_add (b := ε/2) (d := ε/2) ?_ ?_) (add_halves _).le
    · rw [← shift_apply, ← shift_apply, LinearIsometryEquiv.dist_map]
      exact hw
    · rw [← (shift u⁻¹).dist_map, shift_apply, shift_apply, inv_smul_smul, ← mul_smul]
      exact hu

end Space
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
