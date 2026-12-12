module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Probes
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Concentration
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Density

/-!
# Testing axial agreement with high probability

Applies simultaneous concentration to gauge errors at the countably
many standard axial probes. Extends axial metric by continuity in
temperatures and widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Places Tensor Tensor.Flat Filter Topology
open Presentation ShiftedLattice Figure

variable [Sound] [Frames] [HasCellAction] {v : Profile}

theorem pick (g : Gauge v) : Nonempty (Pick v) := by
  let f : Side × ℚ × ℚ × ℚ × ℚ × ℚ → (t : ℝ) → Sample v t → ℝ :=
    fun (side, r, x, y, y', k) t a =>
      g.error a side (Config.bits (tally (max (r : ℝ) 0) t)) x y y' k
  let : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.east else Side.west)
      (by rintro (_|_); exact ⟨true, rfl⟩; exact ⟨false, rfl⟩)
  have hf : ∀ j, Soft v (fun _ => True) (f j) := by
    rintro ⟨side, r, x, y, y', k⟩ t ht ht0 μ _ b
    let s : Season ℕ := ⟨⟨_, t, ht, ht0⟩, fun _ => side⟩
    exact g.agrees s b (warm s r) (std s r) x y y' k
  obtain ⟨good, mass, ok⟩ := jointConcentration hf
  refine ⟨⟨good, fun {μ} {δ} hd => (mass δ hd).mono fun _ h => h μ trivial, ?_⟩⟩
  intro ι s a ha
  have := g.basic_warm s a
  have h := (g.ridge s).toSurface
  apply Bound.axial (bound h (g.contracts s a))
  intro r x
  let z (y : ℚ) := signed (warm s r) (std s r) x y
  have calls (y y' : ℚ) :
      call ((z y).pt (g.cold s)) ((z y').pt (g.cold s)) =
        call ((z y).pt (s.warm a)) ((z y').pt (s.warm a)) := by
    refine Rat.denseRange_cast.equalizer (continuous_call ..) (continuous_call ..)
      (funext fun k => ?_)
    refine sub_eq_zero.mp <| tendsto_nhds_unique
      (g.detects s a (warm s r) (std s r) x y y' k) ?_
    rw [Metric.tendsto_nhds]
    intro δ hd
    have he : Tendsto s.eps s.U (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨s.eps_zero, .of_forall s.eps_pos⟩
    filter_upwards [he.eventually (eventually_all.mpr fun side =>
      ok (side, r, x, y, y', k) δ hd), ha] with i hok hi
    rw [Real.dist_eq, sub_zero]
    exact hok (s.side i) (a i) hi
  intro y y'
  rw [← len_eq_model h (warm s r) (std s r)]
  exact (dist_eq_of_call (calls y y') (calls y' y)).symm

end Width

theorem TestWidths.of_estimates : TestWidths := fun g => Width.pick g

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
