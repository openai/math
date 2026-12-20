module

public import OAI.NumberTheory.RankCircuits.Freeze.Keel
public import OAI.NumberTheory.RankCircuits.Freeze.FlakeWord
public import OAI.NumberTheory.RankCircuits.Crystal.Cab

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square Crystal

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

theorem string_pull (r s : Row) (Γ : Gamma E) (h c y m j) (v : Move) (i) :
    string r s Γ h c y m j i * (field E).pm (moveActor E v) =
    (field E).pm (moveActor E v) * string r s (pull v Γ) h c y m j i := by
  rw [string_apply,string_apply,← play_reprise]
  congr 2
  standardize
  funext p
  rw [Finset.prod_apply,Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [← Rack.oneRow.eq_def,Rack.oneRow_moveTone]
  rfl

variable (a : Duet) (Γ : Gamma E) (h c : ℕˢ) (y : Strings E) (j : ℤˢ)

/-- Cross-shear ratio, two poles. -/
@[internal] def criss :=
  string (duetRow a 0) (duetRow a 1) Γ h c y 1 j

/-- Down-price ratio for the unary ignition. -/
@[internal] def clasp :=
  string (duetRow a 0) (duetRow a 0) Γ h c y 0 1

variable (i : Iris E)

private theorem criss_eq :
    criss a Γ h c y j i =
      @play E ★[u := job E]((Keys.splice u y h c i.frob (Forecast.bud u i) j) ∘ Loom.readouts a Γ) := by
  rw [criss,string_apply]
  congr 1
  standardize
  funext p
  rw [Finset.prod_apply]
  simp only [one_smul,Function.comp_apply,Keys.splice,Keys.crossRatio,mul_assoc]
  rfl

private theorem clasp_eq :
    clasp a Γ h c y i =
      @play E ★[u := job E]((Keys.spliceLow u y h c i.frob (Forecast.bud u i)) ∘
        Loom.readout (StdDuet.slot a 0) Γ) := by
  rw [clasp,string_apply]
  congr 1
  standardize
  funext p
  rw [Finset.prod_apply]
  simp only [one_smul,zero_smul,zero_add,Function.comp_apply,Keys.spliceLow,Keys.slopeRatio,Job.gate_zero,one_mul]
  rfl

variable [PlaceAPI] (hy : Stringed y) (hp : TestPrime E i.p) (σ : (field E).Gal)
include hy hp

theorem dock_latch :
    dock a Γ h y (i.up σ) * (field E).pm (latch a j i) =
      (reel a Γ).mat (tilt c y σ j) * dock a Γ h y (i.up σ) *
        criss a Γ h c y j i := by
  rw [criss_eq]
  standardize with hy hp
  rw [Loom.play_woven]
  exact @Keys.Reel.intertwine _ _ _ (Loom.reel a Γ) y h c i.frob
    (Forecast.bud _ i) j (Fintype.ofFinite _) (stringed_main _ _ hy)
    (Forecast.bud_dual _ _ hp) σ

theorem dock_chase :
    dock a Γ h y (i.up σ) * (field E).pm (chase a i) =
      dock a Γ c y σ * clasp a Γ h c y i := by
  rw [clasp_eq]
  standardize with hy hp
  rw [Loom.play_horizontal]
  have hh := @Keys.Reel.intertwine_high _ _ _ (Loom.reel a Γ) y h c i.frob
    (Forecast.bud _ i) (Fintype.ofFinite _) (stringed_main _ _ hy)
    (Forecast.bud_dual _ _ hp) σ
  rw [Job.strain_inv] at hh
  exact hh

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
