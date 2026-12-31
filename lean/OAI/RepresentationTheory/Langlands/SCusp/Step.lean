module

public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Normalized real steps
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (K)

/-- Our choice of uniformizer. -/
def key : K := uniformizer K

lemma key_ne : key K ≠ 0 := (uniformizer K).ne_zero

lemma key_pos : 0 < ‖key K‖ := norm_pos_iff.mpr (key_ne K)

lemma key_small : ‖key K‖ < 1 := norm_uniformizer_lt_one K

/-- Radius at valuation t. -/
def radius (t : ℝ) : ℝ := ‖key K‖ ^ t

lemma radius_pos (t) : 0 < radius K t := Real.rpow_pos_of_pos (key_pos K) _

lemma radius_anti : StrictAnti (radius K) :=
  fun _ _ => Real.rpow_lt_rpow_of_exponent_gt (key_pos K) (key_small K)

@[simp] lemma radius_zero : radius K 0 = 1 := Real.rpow_zero ..

lemma radius_add (s t) : radius K (s+t) = radius K s * radius K t :=
  Real.rpow_add (key_pos K) _ _

lemma radius_int (m : ℤ) : radius K m = ‖key K ^ m‖ := by simp [radius]

variable {K}

lemma exists_radius {x : K} (hx : x ≠ 0) : ∃ i : ℤ, ‖x‖ = radius K i := by
  refine ⟨ordInt x, ?_⟩
  rw [radius_int,norm_zpow]
  exact (isUnif_uniformizer K).norm_eq_zpow hx

open Filter Topology

/-- Wall control: a radius sees no levels other than itself nearby. -/
lemma off_wall (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ x : K,
      (‖x‖ ≤ radius K s → ‖x‖ ≤ radius K t) ∧
      (‖x‖ < radius K t → ‖x‖ < radius K s) := by
  filter_upwards [Ioo_mem_nhds (show (⌈t⌉:ℝ) - 1 < t from sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t)) (Int.lt_floor_add_one t)] with s hs x
  by_cases hx : x = 0
  · simp [hx, (radius_pos K t).le, radius_pos]
  obtain ⟨i, hi⟩ := exists_radius hx
  simp only [hi, (radius_anti K).le_iff_ge, (radius_anti K).lt_iff_gt]
  constructor
  · intro h
    have hi' : ⌈t⌉ - 1 < i := by exact_mod_cast hs.1.trans_le h
    exact Int.ceil_le.mp (by omega)
  · intro h
    have hi' : ⌊t⌋ < i := Int.floor_lt.mpr h
    exact hs.2.trans_le (by exact_mod_cast (show ⌊t⌋ + 1 ≤ i by omega))

end OAI.RepresentationTheory.Langlands.SCusp
