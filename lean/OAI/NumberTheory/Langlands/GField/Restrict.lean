module

public import OAI.NumberTheory.Langlands.LFieldGroup
import OAI.NumberTheory.Langlands.ClosureHom.Res

/-!
# Restriction for located Galois fields

`GField.proj` and `GField.res` are surjective homomorphisms; `proj` has kernel
`U`; `res` is functorial.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GField

open Langlands

variable (K : GField)

private lemma gal : K.base.base.IsGalois :=
  (RingHom.isGalois_algebraMap _ _).mpr K.galois

/-- Projection from the absolute Galois group. -/
def proj : AbsGal ℚ →* K.G :=
  (RingHom.galEquiv ℚ K).toMonoidHom.comp (K.base.res K.base.finite K.gal)

lemma emb_proj (σ : AbsGal ℚ) (x : K) : K.emb (K.proj σ x) = σ (K.emb x) := by
  rw [← K.base_emb K.base.finite]
  exact K.base.emb_res K.base.finite K.gal σ x

lemma surjective_proj : Function.Surjective K.proj :=
  (RingHom.galEquiv ℚ K).surjective.comp (K.base.surjective_res K.base.finite K.gal)

lemma ker_proj : K.proj.ker = K.U := by
  rw [← K.range_base, ← K.base.ker_res K.base.finite K.gal]
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact (RingHom.galEquiv ℚ K).map_eq_one_iff

lemma proj_eq_one {σ : AbsGal ℚ} : K.proj σ = 1 ↔ σ ∈ K.U := by
  rw [← MonoidHom.mem_ker, ker_proj]
  rfl

lemma continuous_proj : Continuous K.proj := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  apply Filter.mem_map.mpr
  refine Filter.mem_of_superset K.U.mem_nhds_one fun σ hσ => ?_
  show K.proj σ ∈ s
  rw [K.proj_eq_one.mpr hσ]
  exact mem_of_mem_nhds hs

variable {K L M : GField}

/-- Restriction of Galois groups. -/
def res (h : K ≤ L) : L.G →* K.G :=
  L.proj.liftOfSurjective L.surjective_proj ⟨K.proj, by
    rw [ker_proj, ker_proj]
    exact LField.U_le.mpr (toLField_le.mpr h)⟩

@[simp] lemma res_proj (h : K ≤ L) (σ : AbsGal ℚ) :
    res h (L.proj σ) = K.proj σ := by
  simp [res, MonoidHom.liftOfSurjective]

lemma incl_res (h : K ≤ L) (τ : L.G) (x : K) :
    incl h (res h τ x) = τ (incl h x) := by
  obtain ⟨σ, rfl⟩ := L.surjective_proj τ
  apply L.emb.injective
  rw [res_proj, emb_incl, emb_proj, emb_proj, emb_incl]

lemma surjective_res (h : K ≤ L) : Function.Surjective (res h) := by
  intro τ
  obtain ⟨σ, rfl⟩ := K.surjective_proj τ
  exact ⟨_, res_proj h σ⟩

@[simp] lemma res_refl (h : K ≤ K) : res h = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro τ
  obtain ⟨σ, rfl⟩ := K.surjective_proj τ
  exact res_proj h _

@[simp] lemma res_res (h : K ≤ L) (h' : L ≤ M) (τ : M.G) :
    res h (res h' τ) = res (h.trans h') τ := by
  obtain ⟨σ, rfl⟩ := M.surjective_proj τ
  simp

end OAI.NumberTheory.Langlands.GField
