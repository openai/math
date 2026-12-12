module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.LocalPrice
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale

/-!
## Sum conditions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

def heat (c : LocalIndex K) (t : ℝ) : ℝ :=
  match c with
  | none => 0
  | some _ => t

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def Plus (P : LocalPrice v c t) (w : ℝ) [Finite X] (L : Layout Plane X) : Prop :=
  ∀ x y, P.ρ L (x+y) ^ w⁻¹ ≤ P.ρ L x ^ w⁻¹ + P.ρ L y ^ w⁻¹

lemma Plus.sum {P : LocalPrice v c t} [Finite X] (hw : 0 < w)
    (h : P.Plus w LX) [Fintype I] (x : I → X → K) :
    P.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, P.ρ LX (x i) ^ w⁻¹ := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (inv_pos.mpr hw).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

def Weak (P : LocalPrice v c t) (w : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), P.Plus w L

def TriangleBound (P : LocalPrice v c t) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {s : Finset Plane}
    {u : ℝ}, 0 < u → width s + heat c t ≤ u → L.supp ⊆ s → P.Plus u L

lemma isClosed_triangleBound (v : Profile) (c : LocalIndex K) (t : ℝ) :
    IsClosed {P : LocalPrice v c t | P.TriangleBound} := by
  simp only [TriangleBound,Plus,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i X _ _ L s u hu _ _ x y
  have con (z) := (continuous_ρ (v := v) (c := c) (t := t) L z).rpow_const
    (fun _ => Or.inr (inv_pos.mpr hu).le)
  exact isClosed_le (con _) ((con _).add (con _))

instance : CompactSpace {P : LocalPrice v c t // P.TriangleBound} :=
  isCompact_iff_compactSpace.mp (isClosed_triangleBound ..).isCompact

lemma TriangleBound.shift {P : LocalPrice v c t} (h : P.TriangleBound) (hv : Stable v) (z : Plane) :
    (P.shift hv z).TriangleBound := by
  intro X _ _ L s u hu hu' hL x y
  simp only [shift_ρ]
  refine h hu (s := s.image (z + ·)) (by rwa [width_shift]) ?_ _ _
  rw [Layout.supp_map,Finset.coe_image]
  exact Set.image_mono hL

end LocalPrice

abbrev LocalFamily (K : Subfield ℂ) (v : Profile) (t : ℝ) :=
  (c : LocalIndex K) → {P : LocalPrice v c t // P.TriangleBound}

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
