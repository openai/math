module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs

/-!
# Existence of linear algebraic quotients

Starting with a line stabilizer from the Chevalley theorem, we construct
an algebraic group homomorphism realizing the quotient, rational over the
same field. Concretely: pass to the span of the line orbit; then use the
action on N-invariants of End of that span.

The construction works also for nonclosed groups, but images can then
fail to be closed. For closed algebraic groups see `Group.Descent` for
factorization of regular maps from the source that are constant on fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set
open Function (Injective Surjective)

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {K : Type} [Field K] [Algebra K ℂ]

/-! ## Subrepresentations -/

theorem Regular.of_subrep {X : Type} [Group X] [Preaffine X] [RegularInv X]
    {ρ : X →* GL n ℂ} {σ : X →* GL m ℂ} (hρ : Regular ρ)
    {A : Matrix n m ℂ} (hi : Injective A.mulVec)
    (h : ∀ g, A * (σ g).val = (ρ g).val * A) :
    Regular σ := by
  obtain ⟨B, hB⟩ := minj_iff_leftInverse.mp hi
  have e (g) : (σ g).val = B * ((ρ g).val * A) := by
    rw [← h, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  apply regular_units_hom
  simp only [e]
  fun_prop

private theorem conj_comm {G : Type} [Group G] (ρ : G →* GL n ℂ)
    (x g : G) (v : n → ℂ) :
    (ρ x).val *ᵥ (ρ g).val *ᵥ v = (ρ g).val *ᵥ (ρ (g⁻¹ * x * g)).val *ᵥ v := by
  simp only [mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]

section

variable {X : Type} [Group X] [HasSigma X]
variable {G : Subgroup X} {ρ : G →* GL n ℂ}

theorem RationalOn.of_subrep (hr : RationalOn K ρ)
    {σ : G →* GL m ℂ} {A : Matrix n m ℂ}
    (hi : Injective A.mulVec) (ha : IsRationalPoint K A)
    (h : ∀ g, A * (σ g).val = (ρ g).val * A) :
    RationalOn K σ := by
  rw [rationalOn_gl_iff] at hr ⊢
  rw [rationalOn_iff]
  intro τ hτ g g' hg
  apply mat_cancel_left hi
  rw [h g']
  simpa only [twist_matrix_mul, ha τ hτ, hr.twist_eq hτ hg]
    using congrArg (twist τ) (h g)

variable [Preaffine X] [RegularInv X]

theorem Regular.exists_subrep (hρ : Regular ρ) (hr : RationalOn K ρ)
    {S : Submodule ℂ (n → ℂ)}
    (hd : DefinedOver K (S : Set (n → ℂ))) (hs : ∀ g, MatStable (ρ g).val S) :
    ∃ (d : ℕ) (A : Matrix n (Fin d) ℂ) (σ : G →* GL (Fin d) ℂ),
      IsRationalPoint K A ∧ Injective A.mulVec ∧ A.mulVecLin.range = S ∧
      Regular σ ∧ RationalOn K σ ∧
      ∀ g, A * (σ g).val = (ρ g).val * A := by
  obtain ⟨A, ha, hi, ha'⟩ := hd.exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨σ, h⟩ := exists_lift_gl ρ hi (ha'.symm ▸ hs)
  exact ⟨_, A, σ, ha, hi, ha', hρ.of_subrep hi h, hr.of_subrep hi ha h, h⟩

theorem Regular.exists_fixed_subrep (hρ : Regular ρ) (hr : RationalOn K ρ)
    {N : Subgroup G} [hN : N.Normal]
    (hd : DefinedOver K (N.map G.subtype : Set X)) :
    ∃ (d : ℕ) (σ : G →* GL (Fin d) ℂ), Regular σ ∧ RationalOn K σ ∧
      ∀ g, σ g = 1 ↔ ∀ v, (∀ x ∈ N, (ρ x).val *ᵥ v = v) → (ρ g).val *ᵥ v = v := by
  -- The simultaneous fixed space
  let S := ⨅ x ∈ N, LinearMap.eqLocus (ρ x).val.mulVecLin LinearMap.id
  have mem (v) : v ∈ S ↔ ∀ x ∈ N, (ρ x).val *ᵥ v = v := by
    simp [S]
  have hd' : DefinedOver K (S : Set (n → ℂ)) := by
    intro τ hτ v hv
    rw [SetLike.mem_coe, mem] at hv ⊢
    intro x hx
    obtain ⟨y, hy, e⟩ := hd _ hτ.symm (show x.val ∈ _ from ⟨x, hx, rfl⟩)
    have e' : twist τ y.val = x.val := by
      change y.val = _ at e
      rw [e, twist_twist_symm]
    rw [← (rationalOn_gl_iff.mp hr).twist_eq hτ e', ← twist_matrix_mulVec, hv _ hy]
  have hs (g) : MatStable (ρ g).val S := by
    intro v hv
    rw [mem] at hv ⊢
    intro x hx
    rw [conj_comm, hv _ (hN.conj_mem' _ hx _)]
  obtain ⟨d, A, σ, -, hi, he, hσ, hrσ, ha⟩ := hρ.exists_subrep hr hd' hs
  refine ⟨d, σ, hσ, hrσ, fun g => ?_⟩
  simp_rw [← mem, ← he, mat_mem_range]
  constructor
  · rintro h _ ⟨v, rfl⟩
    rw [← msq_mulVec (ha g), h, Units.val_one, one_mulVec]
  · intro h
    refine Units.ext (mat_mulVecLin_injective ?_)
    refine LinearMap.ext fun v => hi ?_
    rw [mulVecLin_apply, mulVecLin_apply, Units.val_one, one_mulVec, msq_mulVec (ha g)]
    exact h _ ⟨v, rfl⟩

/-- Retain a line-stabilizer description with cyclic vector. -/
theorem Regular.exists_cyclic_stab (hρ : Regular ρ) (hr : RationalOn K ρ)
    (hd : DefinedOver K (G : Set X))
    {v : n → ℂ} (hv : IsRationalPoint K v) (hne : v ≠ 0) :
    ∃ (d : ℕ) (σ : G →* GL (Fin d) ℂ) (w : Fin d → ℂ),
      Regular σ ∧ RationalOn K σ ∧ IsRationalPoint K w ∧ w ≠ 0 ∧
      Submodule.span ℂ (range fun g => (σ g).val *ᵥ w) = ⊤ ∧
      ∀ g, (ρ g).val *ᵥ v ∈ ℂ ∙ v ↔ (σ g).val *ᵥ w ∈ ℂ ∙ w := by
  let S := Submodule.span ℂ (range fun g => (ρ g).val *ᵥ v)
  have hd' : DefinedOver K (S : Set (n → ℂ)) := by
    apply DefinedOver.sub_span
    rintro τ hτ _ ⟨g, rfl⟩
    let g' : G := ⟨_, hd τ hτ g.prop⟩
    have e : twist τ g.val = g'.val := rfl
    exact ⟨g', by rw [twist_matrix_mulVec, hv τ hτ, (rationalOn_gl_iff.mp hr).twist_eq hτ e]⟩
  have hs (g) : MatStable (ρ g).val S := by
    apply matStable_span_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨g * x, by simp [mulVec_mulVec]⟩
  obtain ⟨d, A, σ, hra, hi, he, hσ, hrσ, ha⟩ := hρ.exists_subrep hr hd' hs
  obtain ⟨w, hw⟩ : ∃ w, A *ᵥ w = v := by
    rw [← mat_mem_range, he]
    exact Submodule.subset_span ⟨1, by simp⟩
  refine ⟨d, σ, w, hσ, hrσ, ?_, ?_, ?_, fun g => ?_⟩
  · intro τ hτ
    apply hi
    conv_lhs => rw [← hra τ hτ]
    rw [← twist_matrix_mulVec, hw, hv τ hτ]
  · exact fun h => hne (by rw [← hw, h, mulVec_zero])
  · apply Submodule.map_injective_of_injective (f := A.mulVecLin) hi
    rw [Submodule.map_top, he, Submodule.map_span, ← range_comp]
    have : A.mulVecLin ∘ (fun g => (σ g).val *ᵥ w) = fun g => (ρ g).val *ᵥ v :=
      funext fun g => by rw [Function.comp_apply, mulVecLin_apply, msq_mulVec (ha g), hw]
    rw [this]
  · rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton, ← hw,
      ← msq_mulVec (ha g)]
    exact exists_congr fun a => by rw [← mulVec_smul, hi.eq_iff]

end

/-! ## Eigenlines -/

open Module

/-- From a spanning family of eigenvectors, one gets a dual eigenvector
even for simultaneous eigenconditions. -/
theorem exists_dual_eigen {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {s : Set V} (hs : Submodule.span k s = ⊤) {v : V} (hv : v ∈ s) (hne : v ≠ 0) :
    ∃ f : Dual k V, f v = 1 ∧ ∀ T : V →ₗ[k] V, (∀ w ∈ s, T w ∈ k ∙ w) →
      ∀ c : k, T v = c • v → T.dualMap f = c • f := by
  classical
  obtain ⟨b, hb, hvb, hb', hli⟩ := exists_linearIndepOn_id_extension
    (show LinearIndepOn k id {v} by rw [linearIndepOn_singleton_iff]; exact hne)
    (singleton_subset_iff.mpr hv)
  have hsp : ⊤ ≤ Submodule.span k (range ((id : V → V) ∘ (Subtype.val : b → V))) := by
    simpa [← hs] using (Submodule.span_le.mpr hb')
  let B := Basis.mk hli hsp
  let i : b := ⟨v, singleton_subset_iff.mp hvb⟩
  have he j : B j = j.val := Basis.mk_apply ..
  have ei : B i = v := he i
  refine ⟨B.coord i, by rw [← ei]; simp, fun T hT c hc => B.ext fun j => ?_⟩
  change B.coord i (T (B j)) = c • B.coord i (B j)
  by_cases e : i = j
  · rw [← e, ei, hc, map_smul]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hT (B j) (by rw [he]; exact hb j.prop))
  rw [← ha]
  simp [Finsupp.single_eq_of_ne e]

section

variable {G : Type} [Group G]

private theorem exists_fixed_tensor
    (N : Subgroup G) [hn : N.Normal] (ρ : G →* GL n ℂ) (v : n → ℂ)
    (hne : v ≠ 0) (hs : Submodule.span ℂ (range fun g => (ρ g).val *ᵥ v) = ⊤)
    (h : ∀ x ∈ N, (ρ x).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ w : n → ℂ, w ≠ 0 ∧ ∀ x ∈ N,
      vecTensor ((ρ x).val *ᵥ v) ((glDual (ρ x)).val *ᵥ w) = vecTensor v w := by
  obtain ⟨f, hf, hd⟩ := exists_dual_eigen hs ⟨1, by simp⟩ hne
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℂ n).surjective f
  refine ⟨w, by rintro rfl; simp at hf, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h _ (N.inv_mem hx))
  have he : (glDual (ρ x)).val *ᵥ w = c • w := by
    rw [glDual_val, ← map_inv]
    apply (dotProductEquiv ℂ n).injective
    rw [dotProductEquiv_transpose_mulVec, map_smul]
    refine hd _ ?_ c hc.symm
    rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h _ (hn.conj_mem' _ (N.inv_mem hx) g))
    exact Submodule.mem_span_singleton.mpr ⟨a, by rw [mulVecLin_apply, conj_comm, ← ha, mulVec_smul]⟩
  rw [he, map_smul, ← vecTensor_smul_left, ← mulVec_smul, hc, map_inv, gl_mulVec_inv_cancel]

end

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
theorem mem_span_of_vecTensor_eq {v v' : n → ℂ} {w w' : m → ℂ}
    (h : vecTensor v w = vecTensor v' w') (hw : w ≠ 0) :
    v ∈ ℂ ∙ v' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  refine Submodule.mem_span_singleton.mpr ⟨w' j / w j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, div_eq_iff hj]
  exact congrFun h.symm (i,j)

/-! ## Quotient -/

theorem Regular.exists_quotient_of_stab
    {X : Type} [Group X] [HasSigma X] [Preaffine X] [RegularInv X]
    {G : Subgroup X} {N : Subgroup G} [N.Normal]
    {ρ : G →* GL n ℂ} (hρ : Regular ρ) (hr : RationalOn K ρ)
    (hG : DefinedOver K (G : Set X)) (hN : DefinedOver K (N.map G.subtype : Set X))
    {v : n → ℂ} (hv : IsRationalPoint K v) (hne : v ≠ 0)
    (h : ∀ g, g ∈ N ↔ (ρ g).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ (d : ℕ) (q : G →* GL (Fin d) ℂ),
      Regular q ∧ RationalOn K q ∧ q.ker = N := by
  obtain ⟨d, σ, u, hσ, hrσ, -, hu, hs, hh⟩ := hρ.exists_cyclic_stab hr hG hv hne
  obtain ⟨w, hw, hf⟩ := exists_fixed_tensor N σ u hu hs (fun g => ((h g).trans (hh g)).mp)
  let r := glTens.comp (σ.prod (glDual.comp σ))
  have h₁ : Regular r := regular_glTens.comp (hσ.prodMk (regular_glDual.comp hσ))
  have h₂ : RationalOn K r := (equivariant_glTens K).comp_rationalOn
    (show RationalOn K (fun g => (σ g, glDual (σ g))) from rationalOn_prod_iff.mpr
      ⟨hrσ, (equivariant_glDual K).comp_rationalOn hrσ⟩)
  obtain ⟨d', q, hq, hrq, hker⟩ := h₁.exists_fixed_subrep h₂ hN
  refine ⟨d', q, hq, hrq, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, hker]
  refine ⟨fun hg => ?_, fun hg _ he => he _ hg⟩
  rw [h, hh]
  have e (x) :
      (r x).val *ᵥ vecTensor u w =
        vecTensor ((σ x).val *ᵥ u) ((glDual (σ x)).val *ᵥ w) :=
    kronecker_mulVec_vecTensor ..
  have hw' : (glDual (σ g)).val *ᵥ w ≠ 0 := by
    rw [← mulVec_zero (glDual (σ g)).val]
    exact (minj_gl _).ne hw
  exact mem_span_of_vecTensor_eq
    ((e g).symm.trans (hg _ (fun x hx => (e x).trans (hf x hx)))) hw'

variable [Chevalley] {G : Subgroup (GL n ℂ)}

/-- A closed normal subgroup, also defined over K, is the kernel of
a K-representation. -/
theorem DefinedOver.exists_quotient {N : Subgroup G} [N.Normal]
    (hG : DefinedOver K (G : Set (GL n ℂ)))
    (hN : DefinedOver K (N.map G.subtype : Set (GL n ℂ))) (hc : ZClosed (N : Set G)) :
    ∃ (d : ℕ) (q : G →* GL (Fin d) ℂ),
      Regular q ∧ RationalOn K q ∧ q.ker = N := by
  obtain ⟨e, v, hv, hne, h⟩ := Chevalley.line K _ (zClosed_zSubgroupClosure _) hN.zSubgroupClosure
  refine Regular.exists_quotient_of_stab (ρ := e.eval.comp G.subtype)
    (e.regular_eval.comp (regular_subgroup_subtype G))
    ((e.equivariant_eval K).restrict _) hG hN hv hne (fun g => ?_)
  apply Iff.trans _ (h g)
  rw [mem_zSubgroupClosure]
  change g ∈ (N : Set G) ↔ g ∈ Subtype.val ⁻¹' Groups.zClosure (Subtype.val '' (N : Set G))
  rw [← zInducing_subtype_val.zClosure_eq, hc.zClosure_eq]

theorem ZClosed.exists_quotient {N : Subgroup G} [N.Normal] (hc : ZClosed (N : Set G)) :
    ∃ (d : ℕ) (q : G →* GL (Fin d) ℂ), Regular q ∧ q.ker = N := by
  obtain ⟨d, q, hq, -, h⟩ := (definedOver_complex _).exists_quotient (definedOver_complex _) hc
  exact ⟨d, q, hq, h⟩

theorem DefinedOver.exists_normal_quotient {N : Subgroup (GL n ℂ)}
    (hG : DefinedOver K (G : Set (GL n ℂ)))
    (hN : DefinedOver K (N : Set (GL n ℂ))) (hc : ZClosed (N : Set (GL n ℂ)))
    (hn : G ≤ Subgroup.normalizer (N : Set (GL n ℂ))) :
    ∃ (d : ℕ) (q : G →* GL (Fin d) ℂ),
      Regular q ∧ RationalOn K q ∧ q.ker = N.subgroupOf G := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hn
  apply hG.exists_quotient _ (hc.subgroupOf G)
  rw [Subgroup.subgroupOf_map_subtype]
  exact hN.inf hG

theorem ZClosed.exists_normal_quotient {N : Subgroup (GL n ℂ)}
    (hc : ZClosed (N : Set (GL n ℂ)))
    (hn : G ≤ Subgroup.normalizer (N : Set (GL n ℂ))) :
    ∃ (d : ℕ) (q : G →* GL (Fin d) ℂ), Regular q ∧ q.ker = N.subgroupOf G := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hn
  exact (hc.subgroupOf G).exists_quotient

end OAI.NumberTheory.Transcendence.Groups
