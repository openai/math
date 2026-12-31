module

public import OAI.NumberTheory.Langlands.AdeleBasic
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Closed embedding of a single factor
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace IdeleClass

variable {K : Type} [Field K] [NumberField K]


/-- Equality of classes plus equality in a single component implies equality. -/
lemma eq_of_mk_eq {x y : Idele K} (h : mk K x = mk K y) (v : Place K)
    (he : x v = y v) : x = y := by
  rw [← div_eq_one, ← map_div, mk_eq_one] at h
  obtain ⟨a,ha⟩ := h
  have eq : a = 1 := by
    have e : (Idele.principal K a) v = 1 :=
      show Idele.eval v (Idele.principal K a) = 1 by
        rw [ha, map_div, div_eq_one]; exact he
    apply Units.ext
    apply (algebraMap K v.Comp).injective
    simpa using congrArg Units.val e
  rwa [eq, map_one, eq_comm, div_eq_one] at ha

lemma single_eq_single {v w : Place K} {x : v.Compˣ} {y : w.Compˣ}
    (h : single v x = single w y) :
    Idele.single v x = Idele.single w y := by
  classical
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({v,w} : Finset _)
  simp at hu
  exact eq_of_mk_eq h u (by simp [hu])

lemma single_injective (v : Place K) : Function.Injective (single v) := by
  intro x y h
  simpa using congrArg (Idele.eval v) (single_eq_single h)

@[simp] lemma single_eq_one (v : Place K) (x : v.Compˣ) : single v x = 1 ↔ x = 1 :=
  (map_eq_one_iff _ (single_injective v))

lemma single_mem_range {v w : Place K} (h : v ≠ w) (x : v.Compˣ) :
    single v x ∈ Set.range (single w) ↔ x = 1 := by
  constructor
  · rintro ⟨y,he⟩
    simpa [h] using congrArg (Idele.eval v) (single_eq_single he.symm)
  · rintro rfl; exact ⟨1, by simp⟩

open Topology in
lemma single_isClosedEmbedding (v : Place K) : IsClosedEmbedding (single v) := by
  have h : IsProperMap (single v) := by
    apply isProperMap_of_comp_of_t2 (map_continuous (single v)) (map_continuous (time K))
    simp only [Function.comp_def, time_single]
    exact isProperMap_localTime _
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨h.continuous, single_injective v, h.isClosedMap⟩
