/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Rack
public import OAI.NumberTheory.RankCircuits.MW.Palette.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable [PlaceAPI] [SQ.Passage]
variable {z : Archive} {T : Torch z} {S : Stage z.main} {R : Rotor (booth T) S}


/-- Coarsening and step. `peg` fixes nominal price. -/
structure Kiwi (R : Rotor (booth T) S) where
  c : ℕˢ
  j : ℤˢ
  ρ : ℝ
  dvd : c ∣ masterN z.E
  nn : 0 ≤ ρ
  peg : HasSt (R.η * labelCost z.E T.level c * S.u * (j:ℝˢ)^2) ρ

section
variable {E : EC.Env}

@[internal] def band (E : EC.Env) (c : ℕˢ) (i : Pixel E) :
    Freeze.Sensor E ⟶ᵢ Cabinet.Dial E :=
  ★[d := job E](fun p => c • Keys.pad d p i)

@[internal] def dyer (E : EC.Env) (l : Level) (c : ℕˢ) (j : ℤˢ) (i : Pixel E) : Ink :=
  resolve E c (j • labels E l i)

theorem dyer_seed (l c j) (i : Pixel E) : Cabinet.Seed E (dyer E l c j i) := by
  have h := labels_mem E l i
  standardize with h
  rw [resolution,map_nsmul,map_zsmul]
  exact nsmul_mem (zsmul_mem h _) _


theorem comb (E : EC.Env) (l c j) (a : Dot E → ℤ) :
    (∑ i, a i • dyer E l c j (std i)) =
    j • resolve E c (hburst E l ★(a)) := by
  suffices ∀ s : Finset (Dot E), (∑ i ∈ s, a i • dyer E l c j (std i)) =
      j • resolve E c (★[y := labels E l](∑ i ∈ s, a i • y i)) by
    rw [this]
    standardize; rfl
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    standardize
    simp [resolution]
  | insert i s h ih =>
    rw [Finset.sum_insert h,ih]
    standardize
    rw [Finset.sum_insert h,resolution,resolution,resolution,smul_add,smul_add]
    rw [smul_comm _ j, smul_comm _ j, smul_comm (a i)]

end

namespace Kiwi
variable (k : Kiwi R)

theorem gram (a : Dot z.E → ℤ) :
    HasSt (R.q (∑ i, a i • dyer z.E T.level k.c k.j (std i)))
      (k.ρ * shots z.E a) := by
  rw [comb,Rotor.q,tint_zsmul,Stage.N]
  have h := labels_height z.E T.level k.dvd ★(a)
  rw [show hshots z.E ★(a) = std (shots z.E a) by standardize; rfl] at h
  change HasSt (R.η * (_ * hvHeight z.E _) / (pencilWidth / _)) _

  have nn := S.unit.1
  rw [show ∀ x : ℝˢ,
    R.η * ((k.j:ℝˢ)^2 * x) / (pencilWidth / S.u) =
    R.η * labelCost z.E T.level k.c * S.u * (k.j:ℝˢ)^2 * std (shots z.E a) +
    R.η * S.u * (k.j:ℝˢ)^2 * (x / pencilWidth - std (shots z.E a) * labelCost z.E T.level k.c)
    by intro x; rw [div_div_eq_mul_div]; ring]
  have t := k.peg.mul (show HasSt (std (shots z.E a)) (shots z.E a) by trop)
  trop

def fruit : Palette R (Dot z.E) where
  x i := band z.E k.c (std i)
  y i := dyer z.E T.level k.c k.j (std i)
  ρ := k.ρ
  nonneg := k.nn
  seed _ := dyer_seed ..
  gram := k.gram
