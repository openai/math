module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionFreedom
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Dimension

/-!
# The spaces of quasimodular forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

open ModularFormClass SlashInvariantFormClass Derivative Module
open scoped Manifold

def mfIncl (N : ℕ) (k : ℤ) : ModularForm Γ(N) k →ₗ[ℂ] (ℍ → ℂ) where
  toFun := DFunLike.coe
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pureForm (N k : ℕ) := (mfIncl N k).range

variable {N k l i d : ℕ} {f g : ℍ → ℂ}

theorem pure_mem (f : ModularForm Γ(N) k) : ⇑f ∈ pureForm N k := ⟨f, rfl⟩

theorem pure_slash_eq (hf : f ∈ pureForm N k) {γ : SL(2,ℤ)} (h : γ ∈ Γ(N)) :
    f ∣[(k:ℤ)] γ = f := by
  obtain ⟨f,rfl⟩ := hf
  exact f.slash_action_eq' _ ⟨_,h,rfl⟩

theorem pure_holo (hf : f ∈ pureForm N k) : MDiff f := by
  obtain ⟨f,rfl⟩ := hf
  exact holo f

theorem pure_cov (hf : f ∈ pureForm N k) : Cov N k f := by
  intro γ h z
  have e := congrFun (pure_slash_eq hf h) z
  rwa [SL_slash_apply, zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀
    (pow_ne_zero _ (denom_ne_zero γ z)), mul_comm (f z)] at e

theorem pure_mul (hf : f ∈ pureForm N k) (hg : g ∈ pureForm N l) :
    f*g ∈ pureForm N (k+l) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  unfold pureForm
  rw [Nat.cast_add]
  exact ⟨f.mul g, rfl⟩

theorem pure_mk (inv : ∀ γ ∈ Γ(N), f ∣[(k:ℤ)] γ = f) (holo : MDiff f)
    (bdd : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (f ∣[(k:ℤ)] γ)) :
    f ∈ pureForm N k := by
  refine ⟨⟨⟨f,?_⟩, holo, ?_⟩, rfl⟩
  · rintro _ ⟨γ,h,rfl⟩
    exact inv γ h
  · intro c hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z
      (hc.mono (Subgroup.map_le_range _ _))).mpr
    exact fun γ _ => bdd γ

variable [NeZero N]

theorem pure_bdd (hf : f ∈ pureForm N k) (γ : SL(2,ℤ)) :
    IsBoundedAtImInfty (f ∣[(k:ℤ)] γ) := by
  obtain ⟨f,rfl⟩ := hf
  exact bdd_at_infty_slash f γ

theorem pure_width (hf : f ∈ pureForm N k) : Width N f := by
  obtain ⟨f,rfl⟩ := hf
  exact ⟨NeZero.pos N, _, hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos N))
    (periodic_comp_ofComplex f (mem_strictPeriods_gamma N)) (holo f) (bdd_at_infty f)⟩

theorem pure_slash (hf : f ∈ pureForm N k) (γ : SL(2,ℤ)) :
    f ∣[(k:ℤ)] γ ∈ pureForm N k := by
  refine pure_mk (fun δ h => ?_) ?_
    (fun δ => by rw [← SlashAction.slash_mul]; exact pure_bdd hf _)
  · rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (γ*δ) γ,
      SlashAction.slash_mul, pure_slash_eq hf ((Gamma_normal N).conj_mem _ h γ)]
  · obtain ⟨f,rfl⟩ := hf
    exact holo (translate f γ)

section
omit [NeZero N]
theorem pure_of_modular {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic]
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F G k] (f : F) (h : (Γ(N) : Subgroup (GL (Fin 2) ℝ)) ≤ G) :
    ⇑f ∈ pureForm N k :=
  pure_mk (fun _ hg => slash_action_eq f _ (h ⟨_, hg, rfl⟩)) (holo f) (fun γ => bdd_at_infty_slash f γ)

theorem pure_full (f : ModularForm 𝒮ℒ k) : ⇑f ∈ pureForm N k :=
  pure_of_modular f (Subgroup.map_le_range _ _)

theorem pure_one : 1 ∈ pureForm N 0 :=
  pure_mem (f := (1 : ModularForm Γ(N) (0:ℤ)))

end

theorem pure_serre (hf : f ∈ pureForm N k) :
    serreDerivative k f ∈ pureForm N (k+2) := by
  have eq (γ : SL(2,ℤ)) :
      serreDerivative k f ∣[(↑(k+2 : ℕ) : ℤ)] γ = serreDerivative k (f ∣[(k:ℤ)] γ) := by
    simpa using serreDerivative_slash_equivariant (k := (k:ℤ)) (γ := γ) (pure_holo hf)
  exact pure_mk (fun γ h => by rw [eq, pure_slash_eq hf h])
    (serreDerivative_mdifferentiable _ (pure_holo hf))
    (fun γ => by rw [eq]; exact ((pure_width (pure_slash hf γ)).regular.serre k).bdd)

theorem pure_triangle : Triangle (pureForm N) timesE diffOp :=
  .mk (fun _ : Unit => LinearMap.id) (fun _ _ h => h ())
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ h _ => (pure_width h).regular)
    (fun _ _ h => ⟨_, pure_serre h, fun _ => rfl⟩)
    (fun k _ h => ⟨_, add_comm 4 k ▸ pure_mul (k := 4) (pure_full E₄) h, fun _ => rfl⟩)

section
omit [NeZero N]
def mixed (N d : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {x | ∃ k i : ℕ, k+2*i ≤ d ∧ ∃ f ∈ pureForm N k, E2^i * f = x}

theorem mixed_gen (hf : f ∈ pureForm N k) (h : k+2*i ≤ d) : E2^i * f ∈ mixed N d :=
  Submodule.subset_span ⟨k,i,h,f,hf,rfl⟩

@[elab_as_elim] theorem mixed_induction {P : ∀ f, f ∈ mixed N d → Prop}
    (gen : ∀ k i (h : k+2*i ≤ d) f (hf : f ∈ pureForm N k), P _ (mixed_gen hf h))
    (add : ∀ f g hf hg, P f hf → P g hg → P _ ((mixed N d).add_mem hf hg))
    (hf : f ∈ mixed N d) : P f hf := by
  -- span_induction via ∀ a.
  suffices ∀ c : ℂ, P _ ((mixed N d).smul_mem c hf) from by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k,i,h,f,hf,rfl⟩ := h
    intro c
    simpa using gen _ _ h _ ((pureForm N k).smul_mem c hf)
  | zero =>
    intro c
    simpa using gen 0 0 (by simp) _ (pureForm N 0).zero_mem
  | add _ _ _ _ a b =>
    intro c
    simpa [smul_add] using add _ _ _ _ (a c) (b c)
  | smul c _ _ a =>
    intro t
    simpa [mul_smul] using a (t*c)

theorem mixed_mul (hf : f ∈ mixed N k) (hg : g ∈ mixed N l) :
    f*g ∈ mixed N (k+l) := by
  induction hf using mixed_induction with
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | gen k' i _ f hf =>
    induction hg using mixed_induction with
    | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | gen l' j _ g hg =>
      rw [mul_mul_mul_comm, ← pow_add]
      exact mixed_gen (pure_mul hf hg) (by omega)

theorem mixed_mono (h : k ≤ d) : mixed N k ≤ mixed N d := by
  intro f hf
  induction hf using mixed_induction with
  | gen _ _ hx _ hf => exact mixed_gen hf (hx.trans h)
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b

theorem mixed_pure (hf : f ∈ pureForm N k) : f ∈ mixed N k := by
  simpa using mixed_gen (i := 0) (d := k) hf (by simp)

theorem mixed_one : 1 ∈ mixed N 0 := mixed_pure pure_one

theorem mixed_E2 : E2 ∈ mixed N 2 := by
  simpa using mixed_gen (i := 1) (d := 2) (pure_one (N := N)) (by decide)

theorem mixed_layer {n} : layer (pureForm N) timesE k n ≤ mixed N k := by
  apply layer_le
  intro l i _ he f hf
  rw [timesE_pow]
  exact mixed_gen hf he.le

end

theorem mixed_width (hf : f ∈ mixed N d) : Width N f := by
  induction hf using mixed_induction with
  | gen _ i _ _ hf =>
    exact ((width_E2.widen (one_dvd N) (NeZero.pos N)).pow i).mul (pure_width hf)
  | add _ _ _ _ a b => exact a.add b

theorem qmCoeff_mem (hf : f ∈ mixed N d) (k i : ℕ) :
    qmCoeff N k i f ∈ pureForm N k := by
  induction hf using mixed_induction with
  | gen _ _ _ _ hf =>
    rw [(pure_cov hf).qmCoeff_eq]
    split
    · rename_i h; exact h.1.symm ▸ hf
    · exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b

def indices (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d+1)) ×ˢ (Finset.range (d+1))).filter fun p => p.1 + 2*p.2 ≤ d

theorem mem_indices {p : ℕ × ℕ} : p ∈ indices d ↔ p.1 + 2*p.2 ≤ d := by
  simp [indices]; omega

theorem qmCoeff_sum (hf : f ∈ mixed N d) :
    ∑ p ∈ indices d, E2^p.2 * qmCoeff N p.1 p.2 f = f := by
  induction hf using mixed_induction with
  | gen k i h f hf =>
    rw [Finset.sum_eq_single_of_mem (k,i) (mem_indices.mpr h)]
    · simp [(pure_cov hf).qmCoeff_eq]
    · intro p _ hne
      rw [(pure_cov hf).qmCoeff_eq, ite_eq_right (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
  | add _ _ _ _ a b => simp [mul_add, Finset.sum_add_distrib, a,b]

variable (N)

private theorem embed (d : ℕ) :
    ∃ T : mixed N d →ₗ[ℂ] ((p : indices d) → pureForm N p.val.1), Function.Injective T := by
  refine ⟨LinearMap.pi fun p => (qmCoeff N p.val.1 p.val.2).restrict
    (fun _ hf => qmCoeff_mem hf _ _), fun f g h => Subtype.ext ?_⟩
  rw [← qmCoeff_sum f.property, ← qmCoeff_sum g.property]
  exact Finset.sum_congr rfl fun p hp => congrArg (E2^p.2 * ·)
    (congrArg Subtype.val (congrFun h ⟨p,hp⟩))

attribute [local instance] MixedTate.Elliptic.finiteDim_ModularForm

instance (k : ℕ) : Module.Finite ℂ (pureForm N k) :=
  Module.Finite.range _

instance (d : ℕ) : Module.Finite ℂ (mixed N d) :=
  Module.Finite.of_injective _ (embed N d).choose_spec

set_option backward.isDefEq.respectTransparency false in
theorem dim_mixed : ∃ C : ℕ, ∀ d, finrank ℂ (mixed N d) ≤ C*(d+1)^3 := by
  obtain ⟨C,h⟩ := MixedTate.Elliptic.dim_ModularForm Γ(N)
  refine ⟨C, fun d => (LinearMap.finrank_le_finrank_of_injective
    (embed N d).choose_spec).trans ?_⟩
  rw [finrank_pi_fintype]
  have hc : Fintype.card (indices d) ≤ (d+1)^2 := by
    simpa [indices, sq] using (Finset.card_filter_le
      ((Finset.range (d+1)) ×ˢ (Finset.range (d+1))) (fun p => p.1+2*p.2 ≤ d))
  apply (Finset.sum_le_card_nsmul _ _ (C*(d+1)) (fun p _ => by
    have e := mem_indices.mp p.property
    exact ((mfIncl N p.val.1).finrank_range_le.trans (h _)).trans
      (Nat.mul_le_mul_left _ (by omega)))).trans
  rw [smul_eq_mul, Finset.card_univ]
  exact (Nat.mul_le_mul_right _ hc).trans (by apply le_of_eq; ring)

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
