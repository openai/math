module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clip
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH

/-! # Changing correction then clipping -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Berk

private lemma clip_eq {v : EReal} {m q c b : ℝ} (hv : v ≠ ⊥) (hc : m ≤ b + c) :
    q - clip m (v + ↑c) = max (-clip b v + (q - c)) (q - m) := by
  induction v
  · contradiction
  · rw [← EReal.coe_add, clip_coe, clip_coe]
    grind
  · rw [EReal.top_add_coe, clip_top, clip_top, max_eq_right]
    linarith

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K]
    {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid K A]

lemma wpsh_clip_correct {s : Set (Berk A)} {v : (A →ₐ[K] K) → EReal} {m : ℝ}
    {c q : (A →ₐ[K] K) → ℝ}
    (finite : ∀ z, v z ≠ ⊥)
    (hv : ∀ b, WPSHOn s fun z => -clip b (v z))
    (hq : WPSHOn s q)
    (hd : WPSHOn s fun z => q z - c z) :
    WPSHOn s fun z => q z - clip m (v z + ↑(c z)) := by
  intro x hx
  obtain ⟨a,ha⟩ := (hq x hx).bounded
  obtain ⟨b,hb⟩ := (hd x hx).bounded
  have hp : WPSHAt x (fun z => q z - m) := by
    simpa only [sub_eq_add_neg] using (hq x hx).add_harm (.const (-m))
  refine ((((hv (m+a+b) x hx).add (hd x hx)).max hp)).congr ?_
  filter_upwards [ha,hb] with z hz he
  exact (clip_eq (finite z) (by linarith [neg_le_abs (q z), le_abs_self (q z - c z)])).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
