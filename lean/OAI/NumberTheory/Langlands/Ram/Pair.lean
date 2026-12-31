module

public import OAI.NumberTheory.Langlands.Ram.Depth

/-!
# Contact of two embeddings

The minimum depth of the difference on integral elements. We truncate
negative depths to zero to simplify the API for unbundled maps; in
the intended use (isometric embeddings) this has no effect.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L M : Type} [NormedField L] [IsUltrametricDist L] [NormedField M]

/-- Contact of embeddings into the same field, in K units. -/
def pair (f g : L → M) : WithTop ℝ :=
  ⨅ x : integers L, max 0 (depth K (f x - g x))

theorem le_pair_iff {f g : L → M} {d : WithTop ℝ} :
    d ≤ pair K f g ↔ ∀ x : integers L, d ≤ max 0 (depth K (f x - g x)) := by
  unfold pair
  refine ⟨fun h x ↦ h.trans ?_, le_ciInf⟩
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ le_max_left _ _⟩ x

theorem pair_nonneg (f g : L → M) : 0 ≤ pair K f g :=
  (le_pair_iff K).mpr fun _ ↦ le_max_left _ _

theorem le_pair_iff_of_pos {f g : L → M} {d : WithTop ℝ} (hd : 0 < d) :
    d ≤ pair K f g ↔ ∀ x : integers L, d ≤ depth K (f x - g x) := by
  simp [le_pair_iff, hd.not_ge]

theorem le_pair {f g : L → M} {d : WithTop ℝ}
    (h : ∀ x : integers L, d ≤ depth K (f x - g x)) :
    d ≤ pair K f g :=
  (le_pair_iff K).mpr fun x ↦ (h x).trans (le_max_right _ _)

theorem pair_eq_top {f g : L → M} :
    pair K f g = ⊤ ↔ ∀ x : integers L, f x = g x := by
  rw [← top_le_iff, le_pair_iff_of_pos K (WithTop.coe_lt_top 0)]
  simp [sub_eq_zero]

@[simp] theorem pair_self (f : L → M) : pair K f f = ⊤ := by
  simp [pair_eq_top]

theorem pair_comm (f g : L → M) : pair K f g = pair K g f :=
  iInf_congr fun _ ↦ congrArg (max 0) (depth_sub_symm K _ _)

theorem pair_comp_isometry (f g : L → M)
    {N : Type} [NormedField N] {k : M → N} (hk : Isometry k) :
    pair K (k ∘ f) (k ∘ g) = pair K f g := by
  unfold pair
  apply iInf_congr
  intro x
  congr 1
  rw [depth_eq_depth, ← dist_eq_norm, ← dist_eq_norm]
  exact hk.dist_eq _ _

theorem pair_le_pair_comp (f g : L → M)
    {P : Type} [NormedField P] [IsUltrametricDist P]
    {k : P → L} (hk : Set.MapsTo k (integers P) (integers L)) :
    pair K f g ≤ pair K (f ∘ k) (g ∘ k) := by
  rw [le_pair_iff]
  intro x
  exact (le_pair_iff K).mp le_rfl ⟨k x, hk x.prop⟩

theorem pair_eq_top_iff {F : Type*} [FunLike F L M] [RingHomClass F L M] {f g : F} :
    pair K (⇑f) (⇑g) = ⊤ ↔ f = g := by
  rw [pair_eq_top]
  refine ⟨fun h ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h _ ↦ by rw [h]⟩
  rcases (integers L).mem_or_inv_mem x with hx | hx
  · exact h ⟨x, hx⟩
  · apply inv_injective
    rw [← map_inv₀, ← map_inv₀]
    exact h ⟨x⁻¹, hx⟩

variable [IsUltrametricDist M]

theorem min_le_pair (f g h : L → M) :
    min (pair K f g) (pair K g h) ≤ pair K f h := by
  by_cases hp : 0 < min (pair K f g) (pair K g h)
  · apply le_pair
    intro x
    exact (le_min ((le_pair_iff_of_pos K hp).mp (min_le_left _ _) x)
      ((le_pair_iff_of_pos K hp).mp (min_le_right _ _) x)).trans
        (min_le_depth_sub_trans K _ _ _)
  · exact (le_of_not_gt hp).trans (pair_nonneg K _ _)

omit [IsUltrametricDist M] in
theorem pair_le_depth_of_nonneg {f g : L → M} (x : integers L)
    (h : 0 ≤ depth K (f x - g x)) :
    pair K f g ≤ depth K (f x - g x) :=
  ((le_pair_iff K).mp le_rfl x).trans (max_le h le_rfl)

end OAI.NumberTheory.Langlands.Ram
