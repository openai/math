module

public import OAI.NumberTheory.Langlands.RankHomLimit
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Changing lattice for a score
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankHom

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (f : RankHom L M) (F G : Score L)

/-- Push through a rank-scaled homomorphism. -/
def mapScore : Score M :=
  letI := Ranked.metricSpace L
  letI := Ranked.metricSpace M
  F.push f f.monotone f.continuous (map_bot _) (map_top _)

@[simp] theorem ge_mapScore (t : ℝ) : (f.mapScore F).ge t = f (F.ge t) := rfl
@[simp] theorem gt_mapScore (t : ℝ) : (f.mapScore F).gt t = f (F.gt t) :=
  letI := Ranked.metricSpace L
  letI := Ranked.metricSpace M
  Score.gt_push _ _

@[simp] theorem id_mapScore : (id L).mapScore F = F := Score.ext rfl

@[simp] theorem comp_mapScore (g : RankHom M N) :
    (g.comp f).mapScore F = g.mapScore (f.mapScore F) :=
  Score.ext rfl

theorem mapScore_mono : Monotone f.mapScore := fun _ _ h t => f.monotone (h t)

theorem mapScore_le_mapScore_iff (h : 0 < f.scale) :
    f.mapScore F ≤ f.mapScore G ↔ F ≤ G :=
  forall_congr' fun _ => f.le_iff_le h _ _

theorem mapScore_injective (h : 0 < f.scale) : Function.Injective f.mapScore := by
  intro F G he
  exact le_antisymm ((f.mapScore_le_mapScore_iff _ _ h).mp he.le)
    ((f.mapScore_le_mapScore_iff _ _ h).mp he.ge)

@[simp] theorem mapScore_constant (c : ℝ) : f.mapScore (.constant c) = .constant c := by
  ext t
  simp [apply_ite f]

@[simp] theorem mapScore_zero : f.mapScore 0 = 0 := f.mapScore_constant 0

@[simp] theorem mapScore_ind (x : L) : f.mapScore (.ind x) = .ind (f x) := by
  ext t
  simp [apply_ite f]

@[simp] theorem mapScore_sup : f.mapScore (F ⊔ G) = f.mapScore F ⊔ f.mapScore G := by
  ext t
  simp

@[simp] theorem mapScore_inf : f.mapScore (F ⊓ G) = f.mapScore F ⊓ f.mapScore G := by
  ext t
  simp

@[simp] theorem mapScore_map (φ : ℝ → ℝ) (hφ : Monotone φ) :
    f.mapScore (F.map φ hφ) = (f.mapScore F).map φ hφ := by
  apply Score.ext_gt
  intro t
  simp [Score.gt_map, f.map_iSup]

@[simp] theorem mapScore_scale (t : ℝ) :
    f.mapScore (F.scale t) = (f.mapScore F).scale t :=
  f.mapScore_map _ _ _

@[simp] theorem mapScore_addConst (t : ℝ) :
    f.mapScore (F.addConst t) = (f.mapScore F).addConst t :=
  f.mapScore_map _ _ _

@[simp] theorem mapScore_map2 (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) :
    f.mapScore (F.map2 G φ hφ) = (f.mapScore F).map2 (f.mapScore G) φ hφ := by
  apply Score.ext_gt
  intro t
  simp [Score.gt_map2, f.map_iSup]

@[simp] theorem mapScore_add : f.mapScore (F + G) = f.mapScore F + f.mapScore G :=
  f.mapScore_map2 _ _ _ _

end RankHom

namespace Score

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankHom L M) {F : Score L}

theorem InRange.mapScore {a b} (h : F.InRange a b) : (f.mapScore F).InRange a b := by
  rw [InRange, ← f.mapScore_constant, ← f.mapScore_constant]
  exact ⟨f.mapScore_mono h.1, f.mapScore_mono h.2⟩

theorem Bounded.mapScore (h : F.Bounded) : (f.mapScore F).Bounded := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, h.mapScore f⟩

theorem FiniteStep.mapScore (h : F.FiniteStep) : (f.mapScore F).FiniteStep := by
  change (Set.range (f ∘ F.ge)).Finite
  rw [Set.range_comp]
  exact h.image _

end OAI.NumberTheory.Langlands.Score
