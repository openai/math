module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price

/-!
# Width volumes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
variable {R : Roster} (S : Shape R)

def panelDim (j : S.Panel) : ℕ := (S.profile j.1).panelDim j.2

/-- Nominal volume in rank one. -/
def volume (w : S.Panel → ℝ) : ℝ :=
  ∏ j, w j ^ S.panelDim j / (S.panelDim j).factorial

lemma volume_pos {w} (hw : ∀ j, 0 < w j) : 0 < S.volume w :=
  Finset.prod_pos fun j _ => div_pos (pow_pos (hw j) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma sum_panelDim : ∑ j, S.panelDim j = S.dim := by rw [Fintype.sum_sigma]; rfl


/-- Vanishing on some whole slots. -/
def PartialWidth (w : S.Panel → ℝ) : Prop :=
  ∀ i, S.SlotWidth i (fun j => w ⟨i,j⟩) ∨ ∀ j, w ⟨i,j⟩ = 0

def principal : S.Panel → ℝ := fun j => principalWidth j.2

lemma valid_principal : S.ValidWidth S.principal :=
  fun _ => inBand_principalWidth (Fact.out : R.p.Prime).one_lt


variable {S} {w v : S.Panel → ℝ} {r : ℝ}

lemma ValidWidth.partialWidth (hw : S.ValidWidth w) : S.PartialWidth w :=
  fun i => Or.inl (hw i)

lemma ValidWidth.smul (hw : S.ValidWidth w) (hr : 0 < r) :
    S.ValidWidth (r • w) :=
  fun i => (hw i).smul hr


lemma PartialWidth.add_full (hw : S.PartialWidth w) (hv : S.ValidWidth v) :
    S.ValidWidth (w + v) := by
  intro i
  cases hw i with
  | inl h => exact h.add (hv i)
  | inr h => simpa [h] using hv i

lemma PartialWidth.nonneg (hw : S.PartialWidth w) (f : (S.Panel → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ v, S.ValidWidth v → 0 ≤ f v) : 0 ≤ f w := by
  have h (t : ℝ) (ht : 0 < t) : 0 ≤ f w + t * f S.principal := by
    simpa using hf _ (hw.add_full (S.valid_principal.smul ht))
  have ct : Continuous (fun t => f w + t * f S.principal) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have := (isClosed_le continuous_const ct).closure_subset
    (closure_mono (fun t (ht : t ∈ Set.Ioi (0:ℝ)) => h t ht)
      (show (0:ℝ) ∈ closure (Set.Ioi 0) from by simp))
  simpa using this

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
