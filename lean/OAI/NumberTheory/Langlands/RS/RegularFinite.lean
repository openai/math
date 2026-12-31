module

public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.RSModel
public import OAI.NumberTheory.Langlands.Tempered
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.BZ.WhOperations
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Pole regularity input for tempered finite tests
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open MGL BZ
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

lemma regular_nonarch [FiniteRS.Theory] [Classification K] [HasNonarchAdmissibility]
    (p : HilbDual (MGL n K)) (ht : p.Tempered) {ψ : AddCharacter K} (hne : ψ ≠ 1)
    {L} (hL : p.rep.sm.fiber.IsWh ψ L) (x) {φ} (hφ : IsLocalSB φ) :
    let w := p.rep.sm.fiber.coeff L x
    ∃ I : Mer, IsIntegral .equal (unipLocalQ n K)
      w (fun g => conj (w g)) φ I ∧ I ∈ Mer.Reg 1 := by
  intro w
  rw [HilbDual.tempered_nonarch] at ht
  have hc := (Irr.tempered_conjugate_iff _).mpr ht
  have H := FiniteRS.Theory.balanced .equal hne ht.generic hc.generic
    (NeZero.pos n) rfl rfl (FiniteRS.isMeasure_unipLocalQ ..)
  have hw : w ∈ Whittaker ψ p.toIrr.rep := by
    rw [Whittaker_congr p.rep_toIrr]
    exact whFn_mem ⟨_, SmRep.isWh_iff.mp hL⟩ x
  have hc' : (fun g => conj (w g)) ∈ Whittaker ψ⁻¹ p.toIrr.conjugate.rep := by
    rw [Whittaker_congr p.toIrr.rep_conjugate]
    exact whittaker_conjugate hw
  obtain ⟨I,hI,_⟩ := H.fe hw hc' hφ
  have b {a : Irr K} (h : a.Tempered) : ∀ t ∈ a.blocks, -0 ≤ t.exp := by
    intro t ht
    rw [h t ht, neg_zero]
  exact ⟨I,hI,(H.value hw hc' hφ hI (b ht) (b hc) (s := 1) (by simp)).2.1⟩

end OAI.NumberTheory.Langlands.RS
