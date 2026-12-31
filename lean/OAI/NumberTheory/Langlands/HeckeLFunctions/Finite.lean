module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeakSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FrobSpectrumTheory.FrobTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
public import OAI.NumberTheory.Langlands.GlobalTateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeSpectral
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# GRH for finite-order characters from Frobenius spectra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands

open Langlands.ArithmeticIntersections Langlands.Explicit _root_.MeasureTheory _root_.NumberField
open scoped ContDiff

theorem weakSpectrum_of_mode
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
    (hs : IsSpectrum S h) (ρ : UDual G) : WeakSpectrum (modeWave S h ρ) := by
  have hp : 0 ≤ poleCoeff ρ := by
    unfold poleCoeff
    split <;> norm_num
  refine WeakSpectrum.of_frequency (modePolar ρ) ?_ (hs.modeZ_bound ρ) ?_
  · simp [modePolar,hp]
  · intro f hf hc
    rw [modeWave_eq, pole_eq_laplace hf.continuous hc]
    simp [modePolar, polarTerm, mul_add]

theorem weakSpectrum_of_artin [ArtinComparison]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    (hs : IsSpectrum S h) (hm : MatchesFrob K S h)
    (ρ : UDual Gal(K/ℚ)) :
    WeakSpectrum (artinExplicit ρ.char).trace :=
  (weakSpectrum_of_mode hs ρ).congr fun _ ↦ ArtinComparison.smooth hs hm ρ

theorem WeakSpectrum.list {ι : Type*} {E : ι → (ℝ → ℂ) → ℂ}
    (h : ∀ i, WeakSpectrum (E i)) (l : List ι) :
    WeakSpectrum fun f ↦ (l.map fun i ↦ E i f).sum := by
  induction l with
  | nil => exact WeakSpectrum.zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

theorem finiteGRH_of_frob [FrobSpectrumTheory] [ArtinComparison] [FiniteArtinTheory]
    [EulerData.ResidueTheory] [GlobalTate] : FiniteGRH where
  grh {F} _ _ {χ} hχ := by
    have hu : χ.IsUnitary := by
      intro x
      let e : HeckeChar F →* ℂ := ⟨⟨fun f ↦ (f x : ℂ), rfl⟩, fun _ _ ↦ rfl⟩
      exact (e.isOfFinOrder hχ).norm_eq_one
    refine WeakSpectrum.grh ?_ (GlobalTate.continuation χ) (GlobalTate.hasFE hu)
    obtain ⟨K,_,_,_,l,hl⟩ := FiniteArtinTheory.hecke hχ
    obtain ⟨S,h,hs,hm⟩ := FrobSpectrumTheory.exists_spectrum K
    exact (WeakSpectrum.list (weakSpectrum_of_artin hs hm) l).congr
      fun f hf hc ↦ (hl f hf hc).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions
