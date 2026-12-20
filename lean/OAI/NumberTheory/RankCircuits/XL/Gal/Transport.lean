module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Smooth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


variable {p q : Nat.Primes} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

lemma Resid.tilt_h0 (r : Resid χ) (u : (Mat (ZMod p))ˣ) : (r.tilt u).h0 = r.h0 := by
  have le (s : Resid χ) (v : (Mat (ZMod p))ˣ) : s.h0 ≤ (s.tilt v).h0 := by
    have h (x : sl p) (hx : x ∈ s.fixSl) : slAdj p v x ∈ (s.tilt v).fixSl := by
      refine (mem_fixSl_comm _).mpr fun g => ?_
      change turn v (s.rho g) * turn v x.val = turn v x.val * turn v (s.rho g)
      rw [← map_mul, s.mem_fixSl_comm.mp hx g, map_mul]
    let f : s.fixSl →ₗ[ZMod p] (s.tilt v).fixSl :=
      (slAdj p v).restrict h
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    intro x y e
    have he : turn v x.val.val = turn v y.val.val :=
      congrArg Subtype.val (congrArg Subtype.val e)
    exact Subtype.ext (Subtype.ext ((turn v).injective he))
  exact (show (r.tilt u).h0 ≤ r.h0 by simpa only [tilt_inv] using le (r.tilt u) u⁻¹).antisymm (le r u)

namespace Transport

variable (u : (Mat ℤ_[p])ˣ)

/-- Conjugation on lifts. -/
def twist : Mat (QL p) ≃ₐ[QL p] Mat (QL p) :=
  turn (turnMap (ink p) u)

lemma twist_inv (X) : twist u⁻¹ (twist u X) = X := by
  rw [twist, twist, map_inv, turn_inv]

lemma twist_inv' (X) : twist u (twist u⁻¹ X) = X := by
  simpa using twist_inv u⁻¹ X

lemma twist_red {X : Mat (QL p)} {A} (h : MatRed X A) :
    MatRed (twist u X) (turn (baseRed p u) A) := by
  rw [twist, turn_def, turn_def, ← map_inv, ← map_inv]
  exact ((MatRed.ink_map _).mul h).mul (MatRed.ink_map _)

lemma twist_one {X : Mat (QL p)} (h : MatRed X 1) : MatRed (twist u X) 1 := by
  simpa only [map_one] using twist_red u h

lemma twist_mem {R : Subalgebra ℤ_[p] (ι → QL p)} {X} (h : MatIn R X) :
    MatIn R (fun i => twist u (X i)) := by
  simp only [twist, turn_def, ← map_inv]
  exact ((MatIn.ink_map _ _).mul h).mul (MatIn.ink_map _ _)

def tip (V : Lifting r) : Lifting (r.tilt (baseRed p u)) where
  rho := (twist u).toMonoidHom.comp V.rho
  continuous := (turn_continuous _).comp V.continuous
  det g := (turn_det _ _).trans (V.det g)
  reduction g := twist_red u (V.reduction g)

lemma tip_mem {R : Subalgebra ℤ_[p] (ι → QL p)} {z : ι → Lifting r} (h : EntriesIn R z) :
    EntriesIn R (tip u ∘ z) :=
  fun g => twist_mem u (h g)

variable (b : Gauge (r.tilt (baseRed p u)))

def pull : Gauge r where
  spin V := twist u⁻¹ (b.spin (tip u V))
  back V := twist u⁻¹ (b.back (tip u V))
  spin_back V := by rw [← map_mul, b.spin_back, map_one]
  back_spin V := by rw [← map_mul, b.back_spin, map_one]
  spin_reduction _ := twist_one _ (b.spin_reduction _)
  back_reduction _ := twist_one _ (b.back_reduction _)
  generate h :=
    ⟨twist_mem _ (b.generate (tip_mem u h)).1,
      twist_mem _ (b.generate (tip_mem u h)).2⟩

lemma pull_slice (V : Lifting r) (g : G) :
    ((pull u b).slice V).rho g = twist u⁻¹ ((b.slice (tip u V)).rho g) := by
  have ht : (tip u V).rho g = twist u (V.rho g) := rfl
  rw [Gauge.slice_rho, Gauge.slice_rho, map_mul, map_mul, ht, twist_inv]
  rfl

lemma pull_mem (z : ι → Lifting r) (R : Subalgebra ℤ_[p] (ι → QL p)) :
    EntriesIn R ((pull u b).slice ∘ z) ↔ EntriesIn R (b.slice ∘ tip u ∘ z) := by
  simp only [EntriesIn, Function.comp_apply, pull_slice]
  refine ⟨fun h g => ?_, fun h g => twist_mem _ (h g)⟩
  simpa only [twist_inv'] using twist_mem u (h g)

end Transport

open Transport in
theorem HasChart.of_tilt (r : LRes p p) (u : (Mat (ZMod p))ˣ)
    (h : HasChart (r.tilt u)) : HasChart r := by
  obtain ⟨w,rfl⟩ := baseRed_surjective p u
  obtain ⟨b, ⟨ch⟩⟩ := h
  refine ⟨pull w b, ⟨{ Index := ch.Index
                       Labels := ch.Labels
                       finiteIndex := ch.finiteIndex
                       finiteLabels := ch.finiteLabels
                       dim := ch.dim.trans (by rw [r.tilt_h0])
                       tone := ch.tone
                       clear := ch.clear
                       coord := fun i => ch.coord i ∘ tip w
                       small := fun _ i => ch.small (Set.mem_univ _) i
                       generation := ?_
                       ties := ?_ }⟩⟩
  · intro ι _ z _ R
    rw [pull_mem, ch.generation (fun _ => Set.mem_univ _)]
    rfl
  · intro ι _ z _
    exact ch.ties (z := tip w ∘ z) (fun _ => Set.mem_univ _)

end OAI.NumberTheory.RankCircuits.XL.Gal
