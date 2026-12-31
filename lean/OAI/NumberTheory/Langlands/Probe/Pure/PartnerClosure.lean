module

public import OAI.NumberTheory.Langlands.Probe.Pure.Calendar
import OAI.NumberTheory.Langlands.Probe.Pure.Closure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# A mesh price and a pure-price comparison simultaneously
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open DG

attribute [local instance] Price.relationAPI_closed Price.brody_closed

/-- At high heights after quoting in mesh units, get not just MeshAccuracy
and MeshMatch (including exact charge formula) but also comparison with
pure-power line prices (Calendar). This permits transferring mass and phase
estimates to the latter without exact charge equality for them. -/
theorem partner {ι : Type} [Fintype ι] (d : ι → ℕ) :
    ∃ B : MeshTable, ∀ ε, 0 < ε → ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat},
      P.Complete → ∀ z : ι → ℂ, (∀ i, B.height ε ≤ (z i).im) →
      ∃ Q, MeshAccuracy d (tests ℤ d A) P Q z ε (B.cost ε) ∧
        (∀ {W}, Calendar d P W → Q.Close (W z) ε) ∧
        (∀ {V}, View d (tests ℚ d A) P V → MeshMatch (V z) Q ((Affine.ints ι).res d A).h ε)
    := by
  obtain ⟨B,c,p,h⟩ := exists_slippage_table d (rate d)
  let B' : MeshTable := { B with
    height := fun ε => max (B.height ε) (buffer (dim d) / ε)
    height_pos := fun ε => (B.height_pos ε).trans_le (le_max_left _ _) }
  refine ⟨B', ?_⟩
  intro ε ep A _ P pc z high
  have high' i : B.height ε ≤ (z i).im := (le_max_left _ _).trans (high i)
  have hz : z ∈ upper := fun i => (B'.height_pos ε).trans_le (high i)
  have f := meshForecast d (A := A) ⟨P,pc⟩
  have sl := h ε ep z high'
  refine ⟨meshPrice d ⟨P,pc⟩ z, ?_, ?_, ?_⟩
  · change MeshAccuracy _ _ _ _ _ _ (B.cost ε)
    rw [funext (c ε)]
    exact f.accuracy (fun i => (p ε).trans (high' i)) (le_min_iff.mp sl).1
  · intro W w
    apply ((daybreak d).compare pc w f hz
      (fun i => inv_anti₀ (B'.height_pos ε) (high i))).mono
    rw [← div_eq_mul_inv, div_le_iff₀ (B'.height_pos ε), mul_comm,
      ← div_le_iff₀ ep]
    exact le_max_right _ _
  · intro V v
    exact (f.from_view_ints v hz).matching (slippage_nonneg d hz) sl

end OAI.NumberTheory.Langlands.Probe.Pure
