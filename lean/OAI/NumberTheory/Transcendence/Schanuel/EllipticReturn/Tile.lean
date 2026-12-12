module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Deck
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Rotation

/-!
# Return disks with tile bounds

Most boundary points of a holomorphic disk in the upper half-plane land
near a deck translate of the target. The tile and depth bounds apply
also on the exceptional set.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open UpperHalfPlane Return Metric MeasureTheory
open scoped MatrixGroups

def InTile (Y : ℝ) (w : ℍ) : Prop :=
  1 / 2 ≤ w.im ∧ w.im ≤ Y ∧ |w.re| ≤ 5

def TileSize (Y : ℝ) (γ : SL(2, ℤ)) : Prop :=
  ∀ i j : Fin 2, |(γ i j : ℝ)| ≤ Real.exp Y

/-- Return from `a` (target chart for most boundary points modulo deck)
to `b` (tag for center). `S` will be a fixed finite set. `H` is accuracy,
`Y` bounds depths and label log-norms. `ε` bounds exceptional cost. -/
structure TileReturn (S : Set SL(2, ℤ)) (H Y ε : ℝ) (a b : CompactRegion) (p : BoundaryRotation Deck) where
  τ : ℂ → ℍ
  hol : AnalyticOnNhd ℂ (fun z => (τ z : ℂ)) (closedBall 0 1)
  center : ‖(τ 0 : ℂ) - (b.1 : ℂ)‖ ≤ Real.exp (-H)
  size (z : Circle) : TileSize Y (p.g z)
  tile (z : Circle) : ∃ δ ∈ S, InTile Y (δ • (p.g z)⁻¹ • τ z)
  q : C(Circle, ℝ)
  nonneg (z : Circle) : 0 ≤ q z
  mean : (∫ z, q z ∂circleMeasure) ≤ ε
  good (z : Circle) : q z < 1 / 2 →
    p.a z = 1 ∧ ‖(((p.g z)⁻¹ • τ z : ℍ) : ℂ) - (a.1 : ℂ)‖ ≤ Real.exp (-H)
  smooth (z : Circle) : p.a z ≠ 1 → Y ≤ q z

variable {Y : ℝ}

theorem InTile.of_region (a : CompactRegion) (hY : 4 ≤ Y) : InTile Y a.1 := by
  have h := a.prop
  have bi : a.1.im ≤ 4 := (Complex.im_le_norm (a.1 : ℂ)).trans h.1
  have br : |a.1.re| ≤ 4 := (Complex.abs_re_le_norm (a.1 : ℂ)).trans h.1
  exact ⟨(by linarith [h.2]), bi.trans hY, br.trans (by norm_num)⟩

theorem TileSize.one (hY : 4 ≤ Y) : TileSize Y (1 : SL(2, ℤ)) := by
  have he : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  intro i j
  change |(((1 : Matrix (Fin 2) (Fin 2) ℤ) i j) : ℝ)| ≤ _
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, Int.cast_one, abs_one]; exact he
  · rw [Matrix.one_apply_ne h, Int.cast_zero, abs_zero]; positivity

theorem M_val : M.val.val = !![1, 2; 0, 1] := by
  change ((ModularGroup.T ^ (2 : ℤ)).val) = _
  rw [ModularGroup.coe_T_zpow]

theorem TileSize.translation (hY : 4 ≤ Y) : TileSize Y M := by
  have he := Real.add_one_le_exp Y
  intro i j
  rw [M_val]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem TileSize.inv {γ : SL(2, ℤ)} (h : TileSize Y γ) : TileSize Y γ⁻¹ := by
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> exact h _ _

namespace TileReturn

variable {S : Set SL(2, ℤ)} {H ε : ℝ}

def const (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) (a b : CompactRegion) (g : Deck)
    (hg : TileSize Y g) (hb : b.1 = g • a.1) : TileReturn S H Y ε a b (.const g) where
  τ _ := b.1
  hol := analyticOnNhd_const
  center := by simp; positivity
  size _ := hg
  tile _ := ⟨1, hS, by simpa [BoundaryRotation.const, hb] using InTile.of_region a hY⟩
  q := 0
  nonneg _ := le_rfl
  mean := by simpa using he
  good _ _ := ⟨rfl, by simp [BoundaryRotation.const, hb]; positivity⟩
  smooth _ hn := False.elim (hn rfl)

def refl (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) (a : CompactRegion) :
    TileReturn S H Y ε a a (.const 1) :=
  const hS hY he a a 1 (TileSize.one hY) (one_smul _ _).symm

def translate (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) :
    TileReturn S H Y ε regionI regionTranslate (.const M) :=
  const hS hY he _ _ _ (TileSize.translation hY) rfl

def back (hS : 1 ∈ S) (hY : 4 ≤ Y) (he : 0 ≤ ε) :
    TileReturn S H Y ε regionTranslate regionI (.const M⁻¹) :=
  const hS hY he _ _ _ (TileSize.translation hY).inv (inv_smul_smul _ _).symm
