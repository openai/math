module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Submodule images along semilinear maps

Unlike `Submodule.map` this spans the image; no surjectivity needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {f : M →ₛₗ[σ] N}
variable {p : Submodule R M} {q : Submodule S N}

/-- Push a submodule along a semilinear map, i.e. span its image. -/
def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  Submodule.span S (f '' p)

lemma spanMap_le : spanMap f p ≤ q ↔ p ≤ q.comap f :=
  Submodule.span_le.trans Set.image_subset_iff

lemma spanMap_mono : Monotone (spanMap f) :=
  fun _ _ h ↦ spanMap_le.mpr (h.trans (spanMap_le.mp le_rfl))

lemma le_comap_spanMap : p ≤ (spanMap f p).comap f :=
  spanMap_le.mp le_rfl

lemma mem_spanMap {m : M} (hm : m ∈ p) : f m ∈ spanMap f p :=
  le_comap_spanMap (f := f) hm

lemma spanMap_eq_map [RingHomSurjective σ] : spanMap f p = p.map f :=
  le_antisymm (spanMap_le.mpr (Submodule.map_le_iff_le_comap.mp le_rfl))
    (Submodule.map_le_iff_le_comap.mpr le_comap_spanMap)

@[simp]
lemma spanMap_id : spanMap LinearMap.id p = p := by
  rw [spanMap_eq_map, Submodule.map_id]

section

variable {T P : Type} [CommRing T] [AddCommGroup P] [Module T P]
variable {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

lemma spanMap_comp (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (p : Submodule R M) :
    spanMap (g.comp f : M →ₛₗ[ρ] P) p = spanMap g (spanMap f p) := by
  refine eq_of_forall_ge_iff fun q ↦ ?_
  simp only [spanMap_le, Submodule.comap_comp]

end

lemma IsBC.spanMap_top (hf : IsBC f) : spanMap f ⊤ = ⊤ := by
  refine top_unique fun n h ↦ ?_
  clear h
  induction n using hf.inductionOn with
  | mem => exact mem_spanMap trivial
  | add _ _ hx hy => exact add_mem hx hy
  | smul _ _ hx => exact Submodule.smul_mem _ _ hx

/-- Restriction of a map to a submodule and its image. -/
def spanMapRestrict (f : M →ₛₗ[σ] N) (p : Submodule R M) : p →ₛₗ[σ] spanMap f p :=
  (f.comp p.subtype).codRestrict _ (fun x ↦ mem_spanMap x.2)

@[simp]
lemma spanMapRestrict_apply (x : p) : (spanMapRestrict f p x : N) = f x := rfl

lemma IsBC.mapQ (hf : IsBC f) (p : Submodule R M) :
    IsBC (p.mapQ _ f le_comap_spanMap) := by
  intro P _ _ k
  obtain ⟨g, hg, hu⟩ := hf (k.comp p.mkQ)
  have hg0 : spanMap f p ≤ g.ker := by
    refine spanMap_le.mpr fun x hx ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mem_ker, hg]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx,
      map_zero]
  let g' := (spanMap f p).liftQ g hg0
  refine ⟨g', ?_, fun k' hk' ↦ ?_⟩
  · rintro x
    obtain ⟨x, rfl⟩ := p.mkQ_surjective x
    exact hg x
  · ext x
    exact DFunLike.congr_fun (hu (k'.comp (spanMap f p).mkQ) (fun y ↦ hk' (p.mkQ y))) x

lemma IsBC.spanMap_eq_of_mapQ (hf : IsBC f) (h : p ≤ q.comap f)
    (hQ : IsBC (p.mapQ q f h)) : spanMap f p = q := by
  let g := hQ.lift (p.mapQ _ f le_comap_spanMap)
  have eq : (spanMap f p).mkQ = g.comp q.mkQ := hf.ext fun x ↦
    (hQ.lift_apply (p.mapQ _ f le_comap_spanMap) (p.mkQ x)).symm
  refine le_antisymm (spanMap_le.mpr h) ?_
  rw [← Submodule.ker_mkQ (spanMap f p), eq, LinearMap.ker_comp]
  rw [← Submodule.map_le_iff_le_comap]
  simp

/-- Base change is inherited by retracts, in the following sense. The
target injection needn't be equipped with a chosen retraction so long as
the map to that target has spanning image. -/
lemma IsBC.of_retract (hf : IsBC f)
    {M' N' : Type} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
    {g : M' →ₛₗ[σ] N'}
    (i : M' →ₗ[R] M) (j : N' →ₗ[S] N)
    (comm : ∀ x, j (g x) = f (i x))
    (split : ∃ p : M →ₗ[R] M', ∀ x, p (i x) = x)
    (span : spanMap g ⊤ = ⊤) :
    IsBC g := by
  obtain ⟨p, hp⟩ := split
  intro _ _ _ k
  let h := (hf.lift (k.comp p)).comp j
  have hh (x) : h (g x) = k x := by simp [h, comm, hp]
  refine ⟨h, hh, fun t ht ↦ ?_⟩
  have : (⊤ : Submodule S N') ≤ (t - h).ker := by
    rw [← span, spanMap_le]
    intro x _
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, ht, hh, sub_self]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique this))

lemma spanMap_spanMapRestrict : spanMap (spanMapRestrict f p) ⊤ = ⊤ := by
  apply Submodule.map_injective_of_injective (spanMap f p).injective_subtype
  rw [Submodule.map_top, Submodule.range_subtype, ← spanMap_eq_map,
    ← spanMap_comp]
  change spanMap (f.comp p.subtype) ⊤ = _
  rw [spanMap_comp, spanMap_eq_map (f := p.subtype), Submodule.map_top,
    Submodule.range_subtype]

end OAI.NumberTheory.Langlands
