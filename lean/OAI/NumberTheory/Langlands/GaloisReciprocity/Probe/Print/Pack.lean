module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Factory
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.WavePair
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pattern

/-!
# Calibration pattern for this probe

Only one marker color required. Stacks together all square c-markers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato.Cal LinearAlgebra.Langlands.MatrixTape

def offset (X : Print K d D) : ℤ :=
  (4 * (X.depth : ℤ)) + (∑ r, 4 * (d.size r : ℤ) * (X.depth : ℤ)) + 1

abbrev pack (X : Print K d D) (hd : d.Basic) : Pattern X.C D where
  R := d.I ⊕ d.J
  J := Unit
  n := d.size
  blocks r := ⟨(hd.size_pos r).ne'⟩
  F := X.F
  τ := X.τ
  j₀ := ()
  e _ := X.offset

def stack (X : Print K d D) (hd : d.Basic) : Stack (X.pack hd).shape (Shape d.size) :=
  Stack.sigma fun r => (X.pack hd).stamp (.c r ()) 1

theorem Sound.pack_valid (h : X.Sound P w m) (hd : d.Basic) :
    (X.pack hd).Valid X.depth where
  film := h.film
  tint := h.tint
  pos := by
    obtain ⟨r, _⟩ := hd.exists_wave_ne true 1
    exact Nat.pos_of_ne_zero (Nat.ne_zero_of_lt (h.tint r).budget)
  shift _ := by
    change _ < X.offset
    unfold offset
    exact lt_add_of_le_of_pos (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
      (by decide)
  large r _ := by
    change 4 * (d.size r : ℤ) * X.depth < X.offset
    unfold offset
    refine lt_add_of_le_of_pos (le_add_of_nonneg_of_le (by positivity) ?_) (by decide)
    exact Finset.single_le_sum (f := fun r => 4 * (d.size r : ℤ) * X.depth)
      (fun _ _ => by positivity) (Finset.mem_univ _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
