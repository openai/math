module

public import OAI.NumberTheory.Langlands.TraceNormProperties
public import OAI.NumberTheory.Langlands.ProductFormula
public import OAI.NumberTheory.Langlands.FiniteUnits
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.AbsDegree

/-!
# Behavior of modulus and level under base change and norm
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

variable {L : Type} [Field L] [NumberField L] (f : K →+* L) {s : Set (Place K)}

namespace Place

open Analysis.Langlands

variable {w : Place L} {v : Place K}

theorem map_mem_ringUnits (h : w.restrict f = v) (x : v.Compˣ) :
    Units.map (map f h).toMonoidHom x ∈ w.ringUnits ↔ x ∈ v.ringUnits :=
  and_congr (map_mem_ring f h x.val) (map_mem_ring f h (x⁻¹).val)

theorem norm_mem_ringUnits (h : w.restrict f = v) {x : w.Compˣ} (hx : x ∈ w.ringUnits) :
    (map f h).normUnits x ∈ v.ringUnits :=
  ⟨norm_mem_ring f h hx.1, norm_mem_ring f h hx.2⟩

theorem modulusUnits_norm (h : w.restrict f = v) (x : w.Compˣ) :
    modulusUnits v.Comp ((map f h).normUnits x) = modulusUnits w.Comp x :=
  Units.ext (RingHom.modulus_algebraNorm (isometry_map f h) _)

theorem localTime_norm (h : w.restrict f = v) (x : w.Compˣ) :
    localTime v.Comp ((map f h).normUnits x) = localTime w.Comp x := by
  simp only [localTime_eq, modulusUnits_norm]

theorem modulusUnits_map (h : w.restrict f = v) (x : v.Compˣ) :
    modulusUnits w.Comp (Units.map (map f h).toMonoidHom x) =
      modulusUnits v.Comp x ^ (map f h).degree := by
  let := normedAlgebraOfIsometry _ (isometry_map f h)
  exact Units.ext (modulus_algebraMap v.Comp w.Comp x.val)

theorem localTime_map (h : w.restrict f = v) (x : v.Compˣ) :
    localTime w.Comp (Units.map (map f h).toMonoidHom x) =
      localTime v.Comp x ^ (map f h).degree := by
  simp only [localTime_eq, modulusUnits_map, map_pow]

end Place

namespace Idele

@[elab_as_elim]
private theorem single_induction {p : Idele K → Prop} (x : Idele K)
    (hsingle : ∀ v y, p (single v y))
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hc : IsClosed {x | p x}) : p x := by
  classical
  obtain ⟨x, rfl⟩ := (equiv K).symm.surjective x
  refine RestrictedProduct.mul_induction (p := fun y => p ((equiv K).symm y))
    x ?_ ?_ hsingle (hc.preimage (equiv K).symm.continuous)
  · simpa using hsingle Classical.ofNonempty 1
  · intro a b ha hb; rw [map_mul]; exact hmul _ _ ha hb

theorem modulus_norm (x : Idele L) : modulus K (norm f x) = modulus L x := by
  refine single_induction x ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop))
  · intro w y
    rw [norm_single f rfl, modulus_single, modulus_single, Place.modulusUnits_norm]
  · intro a b ha hb
    simp only [map_mul, ha, hb]

theorem time_norm (x : Idele L) : time K (norm f x) = time L x := by
  rw [time_apply, modulus_norm, time_apply]

theorem modulus_map (x : Idele K) : modulus L (map f x) = modulus K x ^ f.degree := by
  rw [← modulus_norm f, norm_map, map_pow]

theorem time_map (x : Idele K) : time L (map f x) = time K x ^ f.degree := by
  rw [← time_norm f, norm_map, map_pow]

theorem localTime_norm (x : Idele L) (v : Place K) :
    localTime _ (norm f x v) = ∏ w : v.Fiber f, localTime _ (x w) := by
  simp only [norm_apply, map_prod, Place.localTime_norm]

theorem localTime_map (x : Idele K) {w : Place L} {v : Place K} (h : w.restrict f = v) :
    localTime _ (map f x w) = localTime _ (x v) ^ (Place.map f h).degree := by
  rw [map_apply f h, Place.localTime_map]

theorem map_mem_level (x : Idele K) :
    map f x ∈ level ((fun w => w.restrict f) ⁻¹' s) ↔ x ∈ level s := by
  simp_rw [mem_level, map_apply f rfl, Place.map_mem_ringUnits]
  symm
  exact (Place.restrict_surjective f).forall

theorem norm_mem_level {x : Idele L} (hx : x ∈ level ((fun w => w.restrict f) ⁻¹' s)) :
    norm f x ∈ level s := by
  intro v hv
  rw [norm_apply]
  exact prod_mem fun w _ =>
    Place.norm_mem_ringUnits f w.property (hx w (by simpa [w.property] using hv))

theorem map_mem_supported (x : Idele K) :
    map f x ∈ supported ((fun w => w.restrict f) ⁻¹' s) ↔ x ∈ supported s := by
  have h (w : Place L) : map f x w = 1 ↔ x (w.restrict f) = 1 := by
    rw [map_apply f rfl, Units.ext_iff, Units.ext_iff]
    exact map_eq_one_iff _ (Place.map f rfl).injective
  simp_rw [mem_supported, h]
  symm
  exact (Place.restrict_surjective f).forall

theorem norm_mem_supported {x : Idele L} (hx : x ∈ supported ((fun w => w.restrict f) ⁻¹' s)) :
    norm f x ∈ supported s := by
  intro v hv
  rw [norm_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [hx w (by simpa [w.property] using hv), map_one]

theorem finiteUnits_eq :
    finiteUnits K = level ∅ ⊓ supported (Set.range Place.finite) := by
  ext x
  rw [mem_finiteUnits, Subgroup.mem_inf]
  constructor
  · rintro ⟨h, h'⟩
    constructor
    · rintro (v|v) -
      · exact h v
      · rw [h']; exact one_mem _
    · rintro (v|v) hv
      · exact (hv ⟨v, rfl⟩).elim
      · exact h' v
  · exact fun h => ⟨fun v => h.1 v (by simp), fun v => h.2 v (by simp)⟩

private theorem fin_preimage :
    (fun w : Place L => w.restrict f) ⁻¹' Set.range Place.finite = Set.range Place.finite := by
  ext w
  cases w <;> simp [Place.restrict]

theorem map_mem_finiteUnits (x : Idele K) :
    map f x ∈ finiteUnits L ↔ x ∈ finiteUnits K := by
  simp only [finiteUnits_eq, Subgroup.mem_inf]
  rw [← fin_preimage f, map_mem_supported]
  exact and_congr (map_mem_level f (s := ∅) x) .rfl

theorem norm_mem_finiteUnits {x : Idele L} (hx : x ∈ finiteUnits L) :
    norm f x ∈ finiteUnits K := by
  rw [finiteUnits_eq] at hx ⊢
  exact ⟨norm_mem_level f hx.1, norm_mem_supported f (by rw [fin_preimage]; exact hx.2)⟩

end Idele

theorem map_mem_sUnits (x : Kˣ) :
    Units.map f.toMonoidHom x ∈ sUnits ((fun w => w.restrict f) ⁻¹' s) ↔ x ∈ sUnits s := by
  rw [mem_sUnits, ← Idele.map_principal, Idele.map_mem_level, mem_sUnits]

theorem norm_mem_sUnits {x : Lˣ} (hx : x ∈ sUnits ((fun w => w.restrict f) ⁻¹' s)) :
    f.normUnits x ∈ sUnits s := by
  rw [mem_sUnits, ← Idele.norm_principal]
  exact Idele.norm_mem_level f hx

namespace IdeleClass

theorem modulus_norm (x : IdeleClass L) : modulus K (norm f x) = modulus L x := by
  obtain ⟨x, rfl⟩ := mk_surjective L x
  rw [norm_mk, modulus_mk, modulus_mk, Idele.modulus_norm]

theorem time_norm (x : IdeleClass L) : time K (norm f x) = time L x := by
  rw [time_apply, modulus_norm, time_apply]

theorem modulus_map (x : IdeleClass K) : modulus L (map f x) = modulus K x ^ f.degree := by
  rw [← modulus_norm f, norm_map, map_pow]

theorem time_map (x : IdeleClass K) : time L (map f x) = time K x ^ f.degree := by
  rw [← time_norm f, norm_map, map_pow]

theorem map_mem_level {x : IdeleClass K} (hx : x ∈ level s) :
    map f x ∈ level ((fun w => w.restrict f) ⁻¹' s) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, (Idele.map_mem_level f y).mpr hy, (map_mk f y).symm⟩

theorem norm_mem_level {x : IdeleClass L} (hx : x ∈ level ((fun w => w.restrict f) ⁻¹' s)) :
    norm f x ∈ level s := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, Idele.norm_mem_level f hy, (norm_mk f y).symm⟩

theorem map_mem_finiteUnits {x : IdeleClass K} (hx : x ∈ finiteUnits K) :
    map f x ∈ finiteUnits L := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, (Idele.map_mem_finiteUnits f y).mpr hy, (map_mk f y).symm⟩

theorem norm_mem_finiteUnits {x : IdeleClass L} (hx : x ∈ finiteUnits L) :
    norm f x ∈ finiteUnits K := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, Idele.norm_mem_finiteUnits f hy, (norm_mk f y).symm⟩

end IdeleClass

end OAI.NumberTheory.Langlands
