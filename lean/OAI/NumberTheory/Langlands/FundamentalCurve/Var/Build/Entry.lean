module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Measure


/-!
# Machine query and chart rank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

open MatrixVolume Classical

lemma query (x : Plug (palette T) A) (j : A.pos) :
    (meter T).query x j () = ((x.stamp.chip.place x.hook).ray j).tip := by
  simp only [Meter.query, ModeAlg.entry, ModeAlg.ofCols, ModeAlg.basis, Matrix.mul_apply, Matrix.of_apply]
  by_cases h : j ∈ Set.range x.hook
  · obtain ⟨k,rfl⟩ := h
    rw [Chip.place_at]
    simp
    rfl
  rw [Chip.place_off _ h]
  simp [show ∀ k, j ≠ x.hook k from fun _ e ↦ h ⟨_,e.symm⟩]

lemma query_refl (x : Stamp T) :
    (meter T).query (A := x.src) ⟨x,.refl _⟩ = (meter T).q x := by
  ext j k : 1
  exact (query _ _).trans (congrArg Ray.tip (x.chip.place_at (.refl _) j))

lemma crossing (j) (k) :
    (meter T).queries m.pins j k = (base m).crossing none k j :=
  query _ _

lemma price_diagonal (j) :
    (meter T).diag m.pins j j = 1 + (((base m).width (.inr j)-1) / T.a) • 1 := by
  simp [Meter.diag, base, Frame.width_bare]
  rfl

lemma entry :
    T.M.strip ((meter T).sheet m) = (base m).chart none := by
  ext j k : 1
  simp only [ModeAlg.strip, Matrix.map_apply, Meter.sheet, ModeAlg.attach]
  rcases j with j|j <;> rcases k with k|k
  · by_cases h : j = k
    · subst k
      simp [Frame.center, Frame.width, diagVal]
    simp [h, Frame.off _ _ (Sum.inl_injective.ne h), Frame.side]
  · rw [Frame.off _ _ (by simp), Frame.side, ← crossing]; rfl
  · rw [Frame.off _ _ (by simp), Frame.side, ← crossing]; rfl
  · rw [Matrix.fromBlocks_apply₂₂]
    by_cases h : j = k
    · subst k; rw [price_diagonal, Frame.center]; rfl
    rw [Frame.off _ _ (by simpa), Frame.side]
    simp [Meter.diag, h, base, Frame.bare]

lemma rank_scene :
    rk ((scene T).rel m) =
      (meter T).bonuses m.pins * (meter T).V.mix T.M.a ((meter T).flags m)
        (T.M.strip ((meter T).sheet m)) := by
  rw [entry, rel, play_graph]
  exact (base m).measure (deck_good m)

lemma sheetAt (h : (meter T).static m) (i : Tick) :
    (meter T).sheetAt m i.n = (base m).sheet i := by
  rw [Meter.sheetAt, entry, Frame.sheet, Frame.same_chart]
  · rfl
  exact fun j ↦ Chip.Static.place (h j) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
