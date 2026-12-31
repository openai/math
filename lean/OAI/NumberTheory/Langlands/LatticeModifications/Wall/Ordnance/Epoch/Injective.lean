module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch

/-!
# Line relations in an ordinary epoch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- With panel coordinates (no zero-dimensional fillers), no further
line relations on the epoch rig. This only uses the volume law, so
doesn't require independence results for the successive projective
bundles separately. -/
lemma Epoch.hrz_injective (e : A.Epoch) (pos : ∀ j, 0 < S.panelDim j) (X : A.Rig) :
    Function.Injective X.farm.hrz := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  ext j
  by_contra ne
  change w j ≠ 0 at ne
  let z : S.Panel → ℝ := 1 - (w j)⁻¹ • w
  have eq : X.farm.hrz z = X.farm.hrz 1 := by
    simp [z, hw]
  have p : 0 < S.volume z := by
    rw [← e.gross X z, eq, e.gross]
    exact S.volume_pos (fun _ => zero_lt_one)
  apply p.ne'
  unfold Shape.volume
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [show z j = 0 by simp [z, ne], zero_pow (pos j).ne', zero_div]

/-- In particular no relations among these panel inputs to the
residual (chamber, thus equivariant) line price. -/
lemma Epoch.widthPrice_injective (e : A.Epoch) (pos : ∀ j, 0 < S.panelDim j) :
    Function.Injective S.widthPrice := by
  obtain ⟨X, _⟩ := e.armed.upper_many (ι := Empty) Empty.elim
  intro x y eq
  apply e.hrz_injective pos X
  unfold Farm.hrz Special.hrz
  split
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, eq]
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
