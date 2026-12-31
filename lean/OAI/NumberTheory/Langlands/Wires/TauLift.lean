module

public import OAI.NumberTheory.Langlands.Wires.ThroughBasic
public import OAI.NumberTheory.Langlands.Wires.Tau
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Scalar margin for lifting to large relations

If a relation projects to a free window X with small domain defect, we
can map X into the relation, approximately lifting scalar τ(s) (rank
error ≤ width/s × defect). Thus in ultraproducts we get exact lifting
after an infinitesimal scalar, i.e. an automorphism. This lets us lift
a whole family of arrows given by raw relations after the same
infinitesimal scalar (P5).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u

open Depths

variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
variable (W : Wires N C) [W.Rich] {d s : ℝ} {X Y : N}

/-- Approximate projectivity with scalar margin. -/
lemma tau_lift (hs : 0 < s) {A : C}
    (h : Killed d A) (p : Mor A (W.eval d X)) :
    ∃ f : Mor (W.eval d X) A,
      (len C).rk (tau s _ - f ≫ₐ p) ≤ max d 0 * (len C p.range.quot / s) := by
  have hx := W.killed_eval d X
  obtain ⟨Y,hY⟩ := W.has_rank _ (div_nonneg ((len C).nonneg p.range.quot) hs.le)
  let t := tau s p.range.quot
  have hprof : (len C).profile t.range.obj 0 ≤ W.rank Y := by
    have := W.depthBounded
    rw [tau_range, (len C).profile_D _ hs.le le_rfl, add_zero, hY]
    exact (le_div_iff₀ hs).mpr ((len C).profile_mul_le _ hs.le)
  obtain ⟨g,hg⟩ := W.cover_sharp Y ((hx.quot _).sub t.range) hprof
  obtain ⟨u,hu⟩ := W.projective (W.killed_eval d Y) hg (p.range.proj ≫ₐ t.factor)
  obtain ⟨v,hv⟩ := W.projective hx p.range.proj_epic (g ≫ₐ t.range.incl)
  have hr : (tau s _ - u ≫ₐ v).range ≤ p.range := by
    rw [← Sb.ker_proj p.range, Mor.range_le_ker_iff, Mor.sub_seq, sub_eq_zero,
      Mor.seq_assoc, hv, ← Mor.seq_assoc, hu, Mor.seq_assoc, t.factor_incl]
    exact tau_nat ..
  obtain ⟨f,hf⟩ := W.projective h p.factor_epic (p.range.lift _ hr)
  have he : f ≫ₐ p = tau s _ - u ≫ₐ v :=
    calc
      _ = f ≫ₐ p.factor ≫ₐ p.range.incl := by rw [Mor.factor_incl]
      _ = _ := by rw [← Mor.seq_assoc, hf, Sb.lift_incl]
  refine ⟨f,?_⟩
  rw [he, sub_sub_cancel, ← hY, ← W.len_eval]
  exact ((len C).rk_seq_le_right u v).trans ((len C).rk_le_src v)

/-- Missing-domain length along p. -/
def miss (p : Mor (W.eval d Y) (W.eval d X)) (r : Sb (W.eval d Y)) : ℝ :=
  len C (W.eval d X) - (len C).sb (p.push r)

omit [W.Rich] in
lemma miss_nonneg (p : Mor (W.eval d Y) (W.eval d X)) (r : Sb (W.eval d Y)) :
    0 ≤ W.miss p r :=
  sub_nonneg.mpr ((len C).sb_le _)

/-- Land in a prescribed relation, approximately lifting τ. -/
lemma tau_land (hs : 0 < s)
    (p : Mor (W.eval d Y) (W.eval d X)) (r : Sb (W.eval d Y)) :
    ∃ f : Mor (W.eval d X) (W.eval d Y),
      f.range ≤ r ∧ (len C).rk (tau s _ - f ≫ₐ p) ≤ max d 0 * (W.miss p r / s) := by
  obtain ⟨f,hf⟩ := W.tau_lift hs ((W.killed_eval ..).sub r) (r.incl ≫ₐ p)
  refine ⟨f ≫ₐ r.incl, (f.range_seq_le _).trans (Sb.range_incl r).le, ?_⟩
  rw [Mor.range_seq, Sb.range_incl] at hf
  rw [Mor.seq_assoc, miss, ← (len C).sb_add_quot (p.push r), add_sub_cancel_left]
  exact hf

end OAI.NumberTheory.Langlands.Wires
