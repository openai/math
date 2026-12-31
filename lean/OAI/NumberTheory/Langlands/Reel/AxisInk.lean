module

public import OAI.NumberTheory.Langlands.BlochKato.Script
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.Reel.Phase

/-!
# Axis scripts indexed by Galois label

The script and masks are totalized by zero at bad primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open BlochKato _root_.MeasureTheory
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (C : Reel K) (S : Roll K) (k : ℕ) (i : Bool) (p : Nat.Primes)
    {A : Lab finiteKit}

/-- Geometric flag's finite label. -/
abbrev mark (w : Phase (C.G k) p) := C.record k (C.flag k w)

theorem meas_mark (hp : p ∈ C.good) (s : Set (C.A k)) :
    MeasurableSet[(C.surface S k).m p] ((C.mark k p) ⁻¹' s) := by
  exact (C.surface S k).frob_meas p hp
    ((isClosed_discrete s).preimage ((C.label k).continuous.inv)).measurableSet


def slice : LHom (C.A k → ℝ) (Mask ((C.surface S k).m p)) :=
  if hp : p ∈ C.good then {
    toFun := fun f => .mk (f ∘ C.mark k p)
      (fun s _ => C.meas_mark S k p hp (f ⁻¹' s))
      ((Set.finite_range f).subset (Set.range_comp_subset_range ..))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_sup' := fun _ _ => rfl
    map_inf' := fun _ _ => rfl
  }
  else ⟨0, fun _ _ => (sup_idem 0).symm, fun _ _ => (inf_idem 0).symm⟩

theorem slice_apply (hp : p ∈ C.good) (f) (w) :
    C.slice S k p f w = f (C.mark k p w) := by
  simp only [slice, hp, ↓reduceDIte]; rfl

def beamMap : LHom (C.A k → ℝ) (C.surface S k).D :=
  ((C.surface S k).axis i).comp (((C.surface S k).prime p).comp (C.slice S k p))

theorem beamMap_def (f) :
    C.beamMap S k i p f =
      (C.surface S k).axis i ((C.surface S k).prime p (C.slice S k p f)) :=
  rfl

def beam (g : C.A k) : (C.surface S k).D :=
  C.beamMap S k i p (Pi.single g 1)

def axisInk (t : C.A k → Tone A) : Script (C.surface S k).D A :=
  fun a b => C.beamMap S k i p (fun g => t g a b)


theorem beam_slot (hp : p ∈ C.good) (g) :
    (C.surface S k).Slot (C.beam S k i p g) :=
  Surface.Slot.axis i hp ((C.slice S k p).nonneg (by intro h; simp [Pi.single_apply]; split <;> simp))

theorem beam_disjoint {g h} (ne : g ≠ h) :
    C.beam S k i p g ⊓ C.beam S k i p h = 0 := by
  unfold beam
  rw [← map_inf]
  refine (congrArg _ ?_).trans (map_zero (C.beamMap S k i p))
  funext a
  simp only [Pi.inf_apply, Pi.single_apply, Pi.zero_apply]
  split_ifs <;> simp_all


variable (t : C.A k → Tone A)

theorem axisInk_eq [Fintype (C.A k)] :
    C.axisInk S k i p t = Script.chart (C.beam S k i p) t := by
  funext a b
  simp only [axisInk, Script.chart, Finset.sum_apply, Script.single, beam,
    ← map_smul, ← map_sum]
  apply congrArg
  funext g
  simp [Pi.single_apply]

theorem axisInk_good (hp : p ∈ C.good) (h : ∀ g, (t g).Good) :
    Script.Good (C.beam S k i p) t :=
  ⟨C.beam_slot S k i p hp, fun _ _ ne => C.beam_disjoint S k i p ne, h⟩

theorem axisInk_valid (hp : p ∈ C.good) (h : ∀ g, (t g).Good) :
    (C.axisInk S k i p t).Valid := by
  let := Fintype.ofFinite (C.A k)
  rw [axisInk_eq]
  exact (C.axisInk_good S k i p t hp h).valid


@[simp] theorem axisInk_axisOnly :
    (C.axisInk S k i p t).axisOnly i = C.axisInk S k i p t := by
  funext a b
  simp only [Script.axisOnly, axisInk, beamMap_def, Surface.side_axis_self]

theorem axisInk_axis (hp : p ∈ C.good) (w) :
    (C.axisInk S k i p t).axis i p w = t (C.mark k p w) := by
  funext a b
  simp [Script.axis, axisInk, beamMap_def, slice_apply _ _ _ _ hp]

@[simp] theorem axisInk_rel : (C.axisInk S k i p t).rel = 0 := by
  funext z a b
  simp [Script.rel, axisInk, beamMap_def]

theorem axisInk_axis_of_ne {j q} (hne : j ≠ i ∨ q ≠ p) :
    (C.axisInk S k i p t).axis j q = 0 := by
  funext w a b
  by_cases he : j = i
  · have hq := hne.resolve_left (not_not_intro he)
    simp [Script.axis, axisInk, beamMap_def, he, hq]
  · simp [Script.axis, axisInk, beamMap_def, he]

@[simp] theorem axisInk_zero :
    C.axisInk S k i p (0 : C.A k → Tone A) = 0 := by
  funext a b
  exact map_zero (C.beamMap S k i p)

theorem sum_deg_beam [Fintype (C.A k)] (hp : p ∈ C.good) :
    ∑ g, (C.surface S k).D.deg (C.beam S k i p g) i = logPrime p := by
  rw [← Finset.sum_apply, ← map_sum]
  simp only [beam, ← map_sum, beamMap_def, Surface.deg_axis, Surface.mass_prime]
  simp [-map_sum, slice_apply _ _ _ _ hp, Pi.single_apply]
end OAI.NumberTheory.Langlands.Reel
