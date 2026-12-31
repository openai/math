module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Column
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Two-chart fee lemma

For `rates:sort`. Read a mixed column fee in a common presentation, then
also in its physical realization. The comparison is exact when the
temperature vector is below the available through-depth.

`C`: source for both frame columns (via `f`) and digit (via `g`).
A shear acts jointly on this source. `L ≤ C` is a denominator for the
unmixed input in both charts; in columns it need only be correct modulo
discardable depth (`Play.Same`).
`H ≤ C` supplies prescribed-temperature floors in both charts.
Assume kernel inclusions ensuring that quotients by the final denominator
read exactly under both maps. We do not need either whole map injective.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass

open ArithmeticGeometry.Langlands


open Submodule Play Digit

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {C V Z : Type} [AddCommGroup V] [Module (AinfC p) V]
  [AddCommGroup C] [Module (AinfC p) C]
  [AddCommGroup Z] [Module (AinfC p) Z]
variable {ι : Type}

lemma sink_image (f : C →ₗ[A] V) (q : ℚ) (L : Submodule A C) :
    (sink q L).map f = sink q (L.map f) := by
  unfold sink
  rw [← map_comp, ← map_comp]
  congr 1
  exact LinearMap.ext fun x => f.map_smul _ _

lemma floor_image (f : C →ₗ[A] V) (d : ℝ) (L : Submodule A C) :
    (floorLat d L).map f = floorLat d (L.map f) := by
  simp only [floorLat, Submodule.map_iSup, sink_image]

lemma sink_all (q : ℚ) (U : ι → Submodule A V) :
    sink q (columns U) = columns (fun i => sink q (U i)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_columns.mpr fun i => ⟨_, mem_columns.mp hx i, rfl⟩
  · intro y hy
    choose x hx hm using fun i => mem_sink.mp (mem_columns.mp hy i)
    exact ⟨x, mem_columns.mpr hx, funext hm⟩

lemma sink_floor {q : ℚ} {d : ℝ} (hd : d ≤ q * logP p) (L : Submodule A V) :
    sink q L ≤ floorLat d L :=
  le_iSup₂_of_le q hd le_rfl

lemma same_map {L M K : Submodule A C} (h : Same K L M) (f : C →ₗ[A] V) :
    Same (K.map f) (L.map f) (M.map f) := by
  rw [Same, ← Submodule.map_sup, ← Submodule.map_sup, h]

lemma equivariant_image {f : C →ₗ[A] V} {T : Module.End A V} {e : C ≃ₗ[A] C}
    (h : ∀ x, f (e x) = T (f x)) (L : Submodule A C) :
    (L.map e.toLinearMap).map f = (L.map f).map T := by
  rw [← map_comp, ← map_comp, show f ∘ₗ e.toLinearMap = T ∘ₗ f from LinearMap.ext h]

lemma equivariant_range {f : C →ₗ[A] V} {T : Module.End A V} {e : C ≃ₗ[A] C}
    (h : ∀ x, f (e x) = T (f x)) : (LinearMap.range f).map T = LinearMap.range f := by
  simpa using (equivariant_image h ⊤).symm

lemma gap_frame {f : C →ₗ[A] V} (D : Submodule A C) (hf : LinearMap.ker f ≤ D) :
    boxGap p (LinearMap.range f) (D.map f) = boxGap p ⊤ D := by
  rw [boxGap, ← Submodule.map_top, boxOut_map_eq _ _ hf, boxGap]

/-- Fee read in a second chart. -/
theorem compare {s : ℝ} {t : ι → ℝ} {q : ℚ} (ht : ∀ i, t i / s ≤ q * logP p)
    {M : Submodule A (ι → V)} {U : ι → Submodule A V}
    {T : Module.End A (ι → V)} {P : Module.End A Z} (hP : Function.Injective P)
    {f : C →ₗ[A] (ι → V)} {g : C →ₗ[A] Z} {e : C ≃ₗ[A] C}
    (hf : ∀ x, f (e x) = T (f x)) (hg : ∀ x, g (e x) = P (g x))
    {L H : Submodule A C} (hr : LinearMap.range f = columns U)
    (hfg : LinearMap.ker f ≤ LinearMap.ker g) (hk : LinearMap.ker g ≤ L)
    (hL : Same (sink q (columns U)) M (L.map f))
    (hH : H.map f = columns (fun i => floorLat (t i / s) (U i))) :
    columnFee s U (M.map T) t =
      s * boxGap p (LinearMap.range g) ((L.map g).map P ⊔ H.map g) := by
  have hL' : Same (sink q (columns U)) (M.map T) ((L.map f).map T) := by
    have hT := equivariant_range hf
    rw [hr] at hT
    simpa only [sink_image, hT] using same_map hL T
  have hz : sink q (columns U) ≤ H.map f := by
    rw [hH, sink_all]
    exact columns_mono fun i => sink_floor (ht i) _
  have hkg : LinearMap.ker g ≤ L.map e.toLinearMap ⊔ H := by
    apply le_sup_of_le_left
    intro x hx
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [LinearMap.mem_ker, hg] at hx
    exact ⟨x, hk (LinearMap.mem_ker.mpr (hP (hx.trans (map_zero P).symm))), rfl⟩
  rw [columnFee, ← hH, hL'.mono hz, ← equivariant_image hf,
    ← Submodule.map_sup, ← hr, gap_frame _ (hfg.trans hkg),
    ← equivariant_image hg, ← Submodule.map_sup, gap_frame _ hkg]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass
