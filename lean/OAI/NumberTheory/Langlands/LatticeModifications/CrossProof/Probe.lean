module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.RatioGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Orient
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Weight
import OAI.NumberTheory.Langlands.AG.DualGrassMass

/-! # Chern class probes on split chains -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

open Fix Step Fix.Ratio

variable {n : ℕ} {E : Type} {x y : Step n E}

variable [Finite E] {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [Grass.API]
  [ChainOrientation p k n E] [CorrMatrix p k n E]

variable (hy : y.rank = 1)

local notation "T" => torus p k n E

variable {K : Type 1} [Field K] {φ : A (torus p k n E) →+* K} {ι : Frac n E ℚ →+* K}
  (F : ClassFormula φ ι)
include hy
include F

private lemma spectral (i : Fin n) {H W : T ⟶ lat p k n}
    {D D' : E → Fin n → ℤ} (h : Ribbon y.down y.rank H W)
    (a : H = splitMap p k D ≫ pi.π _ y.factor)
    (b : W = splitMap p k D' ≫ pi.π _ y.factor)
    (e : D' = D + y.delta {i}) :
    φ (chern h.sheet.obj 1) = ι (weight y i) := by
  rcases y with ⟨t, d, r, pos, le⟩
  change r = 1 at hy
  subst r D'
  cases d
  · have hr : Ribbon false 1 H W := h
    obtain ⟨q⟩ := sheet_weight (i := i) (by
      intro j
      simp [Step.delta]
      split_ifs <;> omega) hr.rev b a
    change φ (chern (QC.dual hr.rev.sheet) 1) = ι (- z ℚ t _)
    rw [chern_dual_one _ hr.rev.rank, chern_iso hr.rev.rank.isBundle q,
      map_neg, map_neg, F.chern]
  · have hr : Ribbon true 1 H W := h
    obtain ⟨q⟩ := sheet_weight (i := i) (by
      intro j
      simp [Step.delta]) hr a b
    change φ (chern hr.sheet.obj 1) = ι (z ℚ t _)
    rw [chern_iso hr.rank.isBundle q, F.chern]

lemma probe (i : Fin n) {D D' : E → Fin n → ℤ} (g : T ⟶ chain p k [y])
    (a : g ≫ src .. = splitMap p k D) (b : g ≫ tgt .. = splitMap p k D')
    (e : D' = D + y.delta {i}) :
    φ (A.pull g (chern (singleLine p k y) 1)) = ι (weight y i) := by
  rw [pull_chern (singleLine_rank ..) ((single p k y).base_iso g)]
  exact spectral hy F i _ (by rw [← a]; rfl) (by rw [← b]; rfl) e

public lemma slot_gap {t : Bool} (s : Slot x y t) (hx : x.rank = 1) (hf : x.factor = y.factor) (d) :
    φ (A.pull (s.place p k hx hy hf) (chern (line p k x y d) 1)) =
      ι (weight y (s.col d)) := by
  rw [← pull_chern (singleLine_rank ..) (side_iso ..), ← A.pull_comp]
  exact probe hy F _ _
    ((Category.assoc ..).trans (s.corner p k hx hy hf d true))
    ((Category.assoc ..).trans (s.corner p k hx hy hf d false)) (by simp [Slot.height])

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
