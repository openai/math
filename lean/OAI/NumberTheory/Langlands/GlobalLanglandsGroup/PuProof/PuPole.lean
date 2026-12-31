module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GeoPole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.RS.RSTemperedPoles
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.EulerData.HasContinuation.RightOrder
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Use of geometric poles in purity: regularity before tempering,
injectivity after. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

namespace PuProof

open _root_.Filter URep.Class

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} [HasCoeff K]
  {N : ℕ∞} {n : ℕ} [NeZero n]

lemma self_regular [RS.FiniteUpper F] [HasFlath] [HasNonarchAdmissibility]
    (g : GeoPole K ι) (hw : WeakCorrTo K ι N) (hn : n ≤ N) (π : UCusp F n)
    (v : FinPlace F) (t : ℝ) (ht : 1 ≤ t) :
    let x := (π.loc (.finite v)).toIrr
    0 ≤ (FiniteRS.pairL x x.dual).ord t := by
  let X := coeff K ι π * coeff K ι π.dual
  have h1 : X.euler.L.ord 1 = -1 := by
    rw [← (g.temp _).ord_completed (by simp), ← EulerData.ord_completedCentered]
    unfold X
    rw [hw.dual hn, g.self (hw.simple hn π)]
  have L := RS.FiniteUpper.law π π.dual
  have eq : ∀ᶠ w in cofinite, (π.pair π.dual).roots w = X.euler.roots w := by
    filter_upwards [π.eventually_spherical, π.dual.eventually_spherical, g.roots X,
      hw.satake hn π, hw.satake hn π.dual] with w hp hd hroot h h'
    obtain ⟨f,hf⟩ := nonempty_frobs K ι w
    rw [L.roots _ hp hd, hroot f hf, ← h f hf, ← h' f hf, ← roots_mul]
  have ht' : 0 < (t : ℂ).re := by simpa using (zero_lt_one.trans_le ht)
  have le : X.euler.L.ord t ≤ (π.pair π.dual).L.ord t := by
    refine le_trans ?_ (L.bound t (by simpa using ht'))
    rcases ht.eq_or_lt with rfl|hlt
    · simp [h1]; split <;> norm_num
    · rw [(g.cont _).ord_L (g.temp X).growth (by simpa)]
      simp [hlt.ne']
  dsimp only
  rw [← HilbDual.toIrr_dual, ← π.loc_dual, FiniteRS.pairL, v.resCard_comp]
  exact L.continuation.regular_local (g.cont _) (g.temp X).growth ht' eq le v

lemma coeff_injective [RS.TemperedPoles F]
    (g : GeoPole K ι) (hw : WeakCorrTo K ι N) (r : Ramanujan F N)
    (hn : n ≤ N)
    (pair : ∀ (π τ : UCusp F n), (coeff K ι π * coeff K ι τ).euler = π.pair τ) :
    Function.Injective (coeff K ι (n := n)) := by
  intro π τ h
  have P := RS.TemperedPoles.poles _ _ (r _ hn π) (r _ hn τ.dual)
  rw [← τ.dual_dual]
  refine P.at_one ?_
  rw [← pair, hw.dual hn, h, g.self (hw.simple hn τ)]
  norm_num

end PuProof
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
