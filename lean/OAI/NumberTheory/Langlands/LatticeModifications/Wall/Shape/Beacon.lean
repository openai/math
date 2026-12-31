module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-!
# A full horizontal dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} {S : Shape R}

open Filter Topology Lab

/-- A width dial whose knob directions span all horizontal variables.
For Marker moment transfer we are free to use this dial locally; not a
statement about campaigns' dials. -/
lemma full_dial (S : Shape R) :
    ∃ d : Dial S (Option S.Panel), d.Valid ∧ ∃ u, d.Lifts u := by
  classical
  have small (x : S.Panel → ℝ) :
      ∃ t : ℝ, 0 < t ∧ S.ValidWidth (S.principal + t • x) := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), S.ValidWidth (S.principal + t • x) := by
      unfold ValidWidth
      rw [eventually_all]
      intro i
      have c : Continuous (fun t : ℝ => fun j => (S.principal + t • x) ⟨i,j⟩) :=
        continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)
      apply (c.tendsto 0).eventually
      simpa using (S.valid_principal i).eventually
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    exact (pos.and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  choose t ht v using fun j => small (Regalia.kronecker j)
  let y : Option S.Panel → S.Panel → ℝ := fun
    | none => S.principal
    | some j => S.principal + t j • Regalia.kronecker j
  have val i : S.ValidWidth (y i) := by
    cases i with
    | none => exact S.valid_principal
    | some j => exact v j

  let d : Dial S (Option S.Panel) := ⟨{
    toFun x := ∑ i, x i • y i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul]
  }⟩
  have hit i : d.width (Pi.single i 1) = y i := by
    change ∑ k, (Pi.single i (1 : ℝ) : _ → ℝ) k • y k = _
    simp [Pi.single_apply]
  refine ⟨d, ⟨⟨none⟩, ?_, ?_⟩, fun j =>
    (t j)⁻¹ • (Pi.single (some j) 1 - Pi.single none 1), ?_⟩
  · intro x pos ne
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
      by_contra! h
      exact ne (le_antisymm h pos)
    change S.ValidWidth (∑ i, x i • y i)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    generalize Finset.univ.erase i = s
    induction s using Finset.induction_on with
    | empty => simpa using (val i).smul hi
    | insert j _ hj ih =>
      rw [Finset.sum_insert hj, add_assoc]
      rcases (pos j).eq_or_lt with h | h
      · simpa only [← h, Pi.zero_apply, zero_smul, zero_add] using ih
      apply ((val j).smul h).partialWidth.add_full ih
  · refine ⟨fun j => principalWidth j.2, ?_⟩
    rw [show qr (fun j => principalWidth j.2) = S.principal by ext; simp [principal]]
    exact ⟨S.valid_principal, _, hit none⟩
  · intro j
    rw [map_smul,map_sub,hit,hit]
    simpa [y] using inv_smul_smul₀ (ht j).ne' (Regalia.kronecker j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
