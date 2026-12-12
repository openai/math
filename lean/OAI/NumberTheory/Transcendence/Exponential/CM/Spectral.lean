module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Data
public import OAI.NumberTheory.Transcendence.Exponential.CM.Values

/-!
# Period classes on spectral lines

Transporting a field action via comparison. This applies both to Lie
of an abelian variety and to Lie of a universal vector extension.
We allow spectral columns to be zero, but assume they span. Each
column determines a ray: up to scaling by its period class it is
algebraic. Each nonzero column is also detected by an algebraic
eigenform.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open CategoryTheory AlgebraicGeometry MClass Module Matrix AGp

/-! ## Class line criterion in Lie -/

variable {G H : AGp (Sp qbar)} {v v' : G.Lie cmPt} {w : H.Lie cmPt} {a a' : MClass}

/-- All coordinates lie on the class line. -/
def Ray (v : G.Lie cmPt) (a : MClass) : Prop :=
  ∀ ω, LieAlgebraic ω → Has (ω v) a

namespace Ray

lemma zero (a) : Ray (0 : G.Lie cmPt) a :=
  fun ω _ => (map_zero ω).symm ▸ Has.zero _

lemma extend (w : G.ratLie) : Ray (G.extend cmPt w) 0 :=
  fun _ h => has_zero.mpr (h _)

lemma add (hv : Ray v a) (hv' : Ray v' a) : Ray (v + v') a := by
  intro ω h
  rw [map_add]
  exact (hv ω h).add (hv' ω h)

lemma scale {c : ℂ} (hv : Ray v a) (hc : Has c a') :
    Ray (c • v) (a' + a) := by
  intro ω h
  rw [map_smul]
  exact hc.mul (hv ω h)

lemma smul {c : ℂ} (hv : Ray v a) (hc : c ∈ qbar) : Ray (c • v) a := by
  simpa using hv.scale (has_zero.mpr hc)

lemma sum {ι : Type*} {f : ι → G.Lie cmPt} {s : Finset ι}
    (h : ∀ i ∈ s, Ray (f i) a) : Ray (∑ i ∈ s, f i) a := by
  intro ω hω
  rw [map_sum]
  exact Has.sum (fun i hi => h i hi ω hω)

lemma map_d (hv : Ray v a) (f : G ⟶ H) : Ray (f.d cmPt v) a := by
  intro ω hω
  refine hv (ω.comp (f.d cmPt)) (fun w => ?_)
  rw [LinearMap.comp_apply, d_extend]
  exact hω _

end Ray

lemma cmPt_ring_apply (c : qbar) : cmPt.toRingHom c = (c : ℂ) := by
  simp [cmPt]

lemma LieAlgebraic.coord {ι : Type*} (b : Basis ι qbar G.ratLie) (i) :
    LieAlgebraic ((extendBasis cmPt b).coord i) := by
  intro w
  rw [Basis.coord_apply, repr_extend, cmPt_ring_apply]
  exact Subtype.property _

lemma exists_form_ne (hv : v ≠ 0) :
    ∃ ω, LieAlgebraic ω ∧ ω v ≠ 0 := by
  by_contra! h
  apply hv
  let b := finBasis qbar G.ratLie
  exact (extendBasis cmPt b).repr.injective (by
    rw [map_zero]
    exact Finsupp.ext (fun i => h _ (LieAlgebraic.coord b i)))

lemma Ray.unique (hv : Ray v a) (hv' : Ray v a') (ne : v ≠ 0) : a = a' :=
  let ⟨ω, hω, he⟩ := exists_form_ne ne
  (hv ω hω).unique (hv' ω hω) he

lemma ray_zero_iff :
    Ray v 0 ↔ ∃ w : G.ratLie, G.extend cmPt w = v := by
  constructor
  · intro h
    let b := finBasis qbar G.ratLie
    let c (i) : qbar := ⟨(extendBasis cmPt b).repr v i,
      has_zero.mp (h _ (LieAlgebraic.coord b i))⟩
    refine ⟨∑ i, c i • b i, ?_⟩
    simp_rw [map_sum, map_smulₛₗ, cmPt_ring_apply]
    simpa only [extendBasis_apply] using (extendBasis cmPt b).sum_repr v
  · rintro ⟨_, rfl⟩
    exact Ray.extend _

lemma ray_iff {z : ℂ} (hz : z ≠ 0) :
    Ray v (mclass z) ↔ ∃ w : G.ratLie, z • G.extend cmPt w = v := by
  constructor
  · intro h
    have : Ray (z⁻¹ • v) 0 := by
      simpa using h.scale (Has.self z).inv
    obtain ⟨w, hw⟩ := ray_zero_iff.mp this
    exact ⟨w, by rw [hw, smul_inv_smul₀ hz]⟩
  · rintro ⟨w, rfl⟩
    simpa using (Ray.extend w).scale (Has.self z)

lemma Ray.bilinear (F : G.Lie cmPt →ₗ[ℂ] H.Lie cmPt →ₗ[ℂ] ℂ)
    (h : ∀ v w, F (G.extend cmPt v) (H.extend cmPt w) ∈ qbar)
    (hv : Ray v a) (hw : Ray w a') : Has (F v w) (a + a') := by
  obtain ⟨z, hz, rfl⟩ := exists_mclass a
  obtain ⟨r, rfl⟩ := (ray_iff hz).mp hv
  rw [map_smul, LinearMap.smul_apply]
  exact (Has.self z).mul (hw _ (h r))

/-! ## Comparison with an action -/

variable {n E : Type*} [Fintype n] [Field E] [NumberField E]

/-- A surjective comparison map respecting a field action,
tested on represented endomorphisms. -/
structure SplitComparison (b : Basis n ℚ E)
    (C : (n → ℂ) →ₗ[ℂ] G.Lie cmPt) (Act : G.End → E → Prop) : Prop where
  surj : Function.Surjective C
  denom (r : E) : ∃ k : ℕ, 0 < k ∧ ∃ f, Act f (k • r)
  action {f r} : Act f r → ∀ x : E →+* ℂ,
    f.d cmPt (C (x ∘ b)) = x r • C (x ∘ b)

namespace SplitComparison

variable {b : Basis n ℚ E}
    {C : (n → ℂ) →ₗ[ℂ] G.Lie cmPt} {Act : G.End → E → Prop}
    (h : SplitComparison b C Act)

def Eigen (Act : G.End → E → Prop) (x : E →+* ℂ) (ω : G.Lie cmPt →ₗ[ℂ] ℂ) : Prop :=
  ∀ f r, Act f r → ∀ v, ω (f.d cmPt v) = x r * ω v

include h

lemma ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : G.Lie cmPt →ₗ[ℂ] V}
    (he : ∀ x : E →+* ℂ, f (C (x ∘ b)) = g (C (x ∘ b))) :
    f = g :=
  (LinearMap.cancel_right h.surj).mp ((embBasis b).ext (by simpa))

variable {x : E →+* ℂ} {ω : G.Lie cmPt →ₗ[ℂ] ℂ}

lemma eigen_iff :
    Eigen Act x ω ↔ ∀ y : E →+* ℂ, y ≠ x → ω (C (y ∘ b)) = 0 := by
  constructor
  · intro hω y hy
    by_contra ne
    apply hy
    ext r
    obtain ⟨k, hk, f, hf⟩ := h.denom r
    have m := hω _ _ hf (C (y ∘ b))
    rw [h.action hf, map_smul, smul_eq_mul, mul_left_inj' ne] at m
    simpa [map_nsmul, hk.ne'] using m
  · intro hz f r hf
    have : ω.comp (f.d cmPt) = x r • ω := by
      refine h.ext (fun y => ?_)
      rw [LinearMap.comp_apply, h.action hf, map_smul, LinearMap.smul_apply]
      by_cases hy : y = x
      · rw [hy]
      · rw [hz y hy, smul_zero, smul_zero]
    exact DFunLike.congr_fun this

lemma eigen_apply (hω : Eigen Act x ω) (z : n → ℂ) :
    ω (C z) = (embBasis b).repr z x * ω (C (x ∘ b)) := by
  conv_lhs => rw [← (embBasis b).sum_repr z]
  simp_rw [map_sum, map_smul, embBasis_apply]
  rw [Finset.sum_eq_single x]
  · rfl
  · intro y _ hy
    rw [h.eigen_iff.mp hω y hy, smul_zero]
  · simp

lemma ne_of_eigen (hω : Eigen Act x ω) (ne : ω ≠ 0) :
    C (x ∘ b) ≠ 0 := by
  intro e
  apply ne
  ext v
  obtain ⟨z, rfl⟩ := h.surj v
  rw [h.eigen_apply hω, e, map_zero, mul_zero, LinearMap.zero_apply]

open Classical in
lemma exists_projector (x : E →+* ℂ) :
    ∃ P : G.Lie cmPt →ₗ[ℂ] G.Lie cmPt,
      (∀ v, Ray v 0 → Ray (P v) 0) ∧
      ∀ y : E →+* ℂ, P (C (y ∘ b)) = if y = x then C (y ∘ b) else 0 := by
  choose k hk f hf using fun i => h.denom (b i)
  refine ⟨∑ i, (x (b.traceDual i) / k i) • (f i).d cmPt, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.sum_apply]
    refine Ray.sum (fun i _ => ?_)
    rw [LinearMap.smul_apply]
    exact (hv.map_d _).smul (qbar.div_mem (emb_mem_qbar x _) (qbar.natCast_mem _))
  · intro y
    have nk (i) : (k i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hk i).ne'
    simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, h.action (hf _),
      smul_smul, map_nsmul, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (nk _),
      ← Finset.sum_smul]
    change ((x ∘ b.traceDual) ⬝ᵥ (y ∘ b)) • _ = _
    rw [dotProduct_embeddings_traceDual]
    split <;> simp

lemma exists_eigen (hx : C (x ∘ b) ≠ 0) :
    ∃ ω, Eigen Act x ω ∧ LieAlgebraic ω ∧ ω (C (x ∘ b)) ≠ 0 := by
  obtain ⟨P, ha, hp⟩ := h.exists_projector x
  obtain ⟨ℓ, hℓ, ne⟩ := exists_form_ne hx
  refine ⟨ℓ.comp P, h.eigen_iff.mpr (fun y hy => ?_), fun v => ?_, ?_⟩
  · rw [LinearMap.comp_apply, hp, ite_eq_right hy, map_zero]
  · exact has_zero.mp (ha _ (Ray.extend v) ℓ hℓ)
  · rw [LinearMap.comp_apply, hp, ite_eq_left rfl]
    exact ne

lemma exists_ray (x : E →+* ℂ) : ∃ a, Ray (C (x ∘ b)) a := by
  obtain ⟨P, ha, hp⟩ := h.exists_projector x
  by_cases h0 : ∀ v, P (G.extend cmPt v) = 0
  · have e : P = 0 := LinearMap.ext_on_range (G.span_extend cmPt) h0
    rw [← (hp x).trans (ite_eq_left rfl), e, LinearMap.zero_apply]
    exact ⟨0, Ray.zero _⟩
  push Not at h0
  obtain ⟨v, ne⟩ := h0
  obtain ⟨z, hz⟩ := h.surj (G.extend cmPt v)
  let c := (embBasis b).repr z x
  have e : P (G.extend cmPt v) = c • C (x ∘ b) := by
    rw [← hz, ← (embBasis b).sum_repr z]
    simp only [map_sum, map_smul, embBasis_apply, hp, smul_ite, smul_zero]
    rw [Finset.sum_eq_single x (fun y _ hy => ite_eq_right hy) (by simp), ite_eq_left rfl]
  have hc : c ≠ 0 := fun he => ne (e.trans (by rw [he, zero_smul]))
  have r := (ha _ (Ray.extend v)).scale (Has.self c⁻¹)
  rw [e, inv_smul_smul₀ hc] at r
  exact ⟨_, r⟩

lemma eigen_apply_rat [DecidableEq n] (hω : Eigen Act x ω) (z : n → ℚ) :
    ω (C (fun i => (z i : ℂ))) =
      x (b.traceDual.equivFun.symm z) * ω (C (x ∘ b)) := by
  rw [h.eigen_apply hω, embBasis_repr]
  simp [Basis.equivFun_symm_apply, dotProduct, Rat.smul_def, mul_comm]

lemma has_eigen_apply (hr : Ray (C (x ∘ b)) a)
    (hω : Eigen Act x ω) (ha : LieAlgebraic ω) (z : n → ℚ) :
    Has (ω (C (fun i => (z i : ℂ)))) a := by
  classical
  rw [h.eigen_apply_rat hω]
  exact (hr _ ha).mul_left (emb_mem_qbar _ _)

lemma ray_of_eigen_apply (hω : Eigen Act x ω) (ha : LieAlgebraic ω)
    (z : n → ℚ) (hne : ω (C (fun i => (z i : ℂ))) ≠ 0) :
    Ray (C (x ∘ b)) (mclass (ω (C (fun i => (z i : ℂ))))) := by
  obtain ⟨a, hr⟩ := h.exists_ray x
  rwa [h.has_eigen_apply hr hω ha z hne]

lemma ne_eigen_apply (hω : Eigen Act x ω) (he : ω (C (x ∘ b)) ≠ 0)
    {z : n → ℚ} (hz : z ≠ 0) :
    ω (C (fun i => (z i : ℂ))) ≠ 0 := by
  classical
  rw [h.eigen_apply_rat hω]
  exact mul_ne_zero ((map_ne_zero x).mpr (LinearEquiv.map_ne_zero_iff _ |>.mpr hz)) he

lemma basis (s : Set (E →+* ℂ)) (hs : ∀ x : E →+* ℂ, C (x ∘ b) ≠ 0 ↔ x ∈ s) :
    ∃ d : Basis s ℂ (G.Lie cmPt), ∀ x : s, d x = C (x.val ∘ b) := by
  classical
  let v (x : s) := C (x.val ∘ b)
  have li : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr (fun f hf x => ?_)
    obtain ⟨ω, hω, _, hne⟩ := h.exists_eigen ((hs _).mpr x.property)
    have e := congrArg ω hf
    rw [map_zero, map_sum, Finset.sum_eq_single x, map_smul, smul_eq_zero] at e
    · exact e.resolve_right hne
    · intro y _ hy
      rw [map_smul, h.eigen_iff.mp hω y.val (Subtype.val_injective.ne hy), smul_zero]
    · simp
  have span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro y -
    obtain ⟨z, rfl⟩ := h.surj y
    rw [← (embBasis b).sum_repr z, map_sum]
    refine Submodule.sum_mem _ (fun x _ => ?_)
    rw [map_smul, embBasis_apply]
    apply Submodule.smul_mem
    by_cases he : C (x ∘ b) = 0
    · exact he.symm ▸ Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨x, (hs _).mp he⟩, rfl⟩
  exact ⟨Basis.mk li span, fun x => Basis.mk_apply ..⟩

lemma eigen_apply_ne_of_ne (hω : Eigen Act x ω) (hne : ω ≠ 0) :
    ω (C (x ∘ b)) ≠ 0 := by
  intro he
  apply hne
  refine h.ext (fun y => ?_)
  by_cases hy : y = x
  · rw [hy]; exact he
  · exact h.eigen_iff.mp hω y hy

lemma eigen_proportional (hω : Eigen Act x ω) (hne : ω ≠ 0)
    {ω'} (hω' : Eigen Act x ω') : ∃ c : ℂ, c • ω = ω' := by
  refine ⟨ω' (C (x ∘ b)) / ω (C (x ∘ b)), h.ext (fun y => ?_)⟩
  rw [LinearMap.smul_apply]
  by_cases hy : y = x
  · rw [hy, smul_eq_mul, div_mul_cancel₀ _ (h.eigen_apply_ne_of_ne hω hne)]
  · rw [h.eigen_iff.mp hω y hy, h.eigen_iff.mp hω' y hy, smul_zero]

lemma eigen_proportional_alg (hω : Eigen Act x ω) (ha : LieAlgebraic ω) (hne : ω ≠ 0)
    {ω'} (hω' : Eigen Act x ω') (ha' : LieAlgebraic ω') :
    ∃ c : qbar, (c : ℂ) • ω = ω' := by
  obtain ⟨c, rfl⟩ := h.eigen_proportional hω hne hω'
  obtain ⟨v, hv⟩ : ∃ v, ω (G.extend cmPt v) ≠ 0 :=
    not_forall.mp (fun h => hne (LinearMap.ext_on_range (G.span_extend _) h))
  refine ⟨⟨c, ?_⟩, rfl⟩
  exact (mul_div_cancel_right₀ c hv) ▸ qbar.div_mem (ha' v) (ha v)

end SplitComparison

end OAI.NumberTheory.Transcendence.Exponential
