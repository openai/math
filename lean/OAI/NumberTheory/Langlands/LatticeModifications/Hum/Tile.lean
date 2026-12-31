module

public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Measure
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
# Unit-weight jet simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum

open Filter Set MeasureTheory

abbrev Tile (ι : Type*) [Fintype ι] (r : ℝ) : Set (ι → ℝ) := simplex 1 r

namespace Tile

variable {ι : Type*} [Fintype ι] {r s : ℝ} {x y : ι → ℝ}

lemma meas : MeasurableSet (Tile ι r) := measurableSet_simplex ..

lemma mono (h : r ≤ s) : Tile ι r ⊆ Tile ι s := simplex_mono _ h

lemma add (hx : x ∈ Tile ι r) (hy : y ∈ Tile ι s) : x + y ∈ Tile ι (r+s) :=
  ⟨add_nonneg hx.1 hy.1, by rw [dotProduct_add]; exact add_lt_add hx.2 hy.2⟩

lemma convex : Convex ℝ (Tile ι r) := by
  intro x hx y hy a b ha hb hs
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Iio r) hx.2 hy.2 ha hb hs

lemma ae_interior (ι : Type*) [Fintype ι] (r : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Tile ι r → x ∈ interior (Tile ι r) := by
  have hf : volume (frontier (Tile ι r)) = 0 := convex.addHaar_frontier volume
  have : ∀ᵐ x ∂volume, x ∉ frontier (Tile ι r) := by rw [ae_iff]; simpa using hf
  filter_upwards [this] with x hx h
  by_contra he
  exact hx ⟨subset_closure h, he⟩

lemma small : volume (Tile ι r) < ⊤ := by
  rw [Tile, volume_simplex (v := 1) (fun _ => zero_lt_one)]
  exact ENNReal.ofReal_lt_top

lemma size [Nonempty ι] (hr : 0 ≤ r) :
    volume.real (Tile ι r) = r ^ Fintype.card ι / (Fintype.card ι).factorial := by
  rw [Tile, volume_real_simplex (v := 1) (fun _ => zero_lt_one), simplexVol_eq, max_eq_left hr]
  simp

lemma size_pos (hr : 0 < r) : 0 < volume.real (Tile ι r) := by
  rw [Tile, volume_real_simplex (v := 1) (fun _ => zero_lt_one)]
  exact simplexVol_pos (fun _ => zero_lt_one) hr

end Tile
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
