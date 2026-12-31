module

public import OAI.NumberTheory.Langlands.Cloud.Thread
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Wires.Up
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-!
# Winding: gap scaling and reduction
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open scoped Ac
variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0, 0}] [A.Central]
variable {d e : {x : ℝ // 0 < x}} (h : d ≤ e)
variable {X Y : A.armor.B.N}

theorem wind_sup (U V : Sb ((A.armor.eye d).eval X)) :
    A.wind h (U ⊔ V) = A.wind h U ⊔ A.wind h V := by
  unfold Cloud.wind
  rw [(A.broaden_exact h).sub_sup, Mor.push_sup]

theorem wind_gap (U V : Sb ((A.armor.eye d).eval X)) :
    gap (A.wind h U) (A.wind h V) = (d : ℝ) / e * gap U V := by
  rw [gap_eq, gap_eq, ← wind_sup]
  simp only [Sb.rk_eq, A.wind_rk, mul_sub]

theorem wind_active_range (f : A.armor.B.Arr X Y) :
    A.wind h ((A.armor.eye d).map f).range =
      ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval Y)).push
        ((A.armor.eye e).map f).range := by
  rw [Cloud.wind, (A.broaden_exact h).sub_range, ← A.thread_after h, Mor.seq_push]
  -- The range at d is the reduction of the wide range
  rw [← Mor.range_seq (g := A.reduce h Y), A.reduce_natural, (A.reduce_epic h X).range_seq]

theorem exists_wind (P : Sb ((A.armor.eye e).eval X)) :
    ∃ Q, A.wind h Q = ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval X)).push P := by
  obtain ⟨f, rfl⟩ := (A.armor.rich e).range P
  exact ⟨_, wind_active_range A h f⟩

theorem thread_natural (f : A.armor.B.Arr X Y) :
    (A.broaden h).map ((A.armor.eye d).map f) ≫ₐ A.thread h Y =
      A.thread h X ≫ₐ (A.armor.eye e).map f := by
  apply (A.reduce_epic h X).cancel.mp
  rw [← Mor.seq_assoc, ← A.reduce_natural, Mor.seq_assoc, A.thread_after,
    ← Mor.seq_assoc (A.reduce h X), A.thread_after]
  exact (A.scalar _ _).natural _

open Depths

private theorem thread_up (X : A.armor.B.N) :
    Aperture.incl.map (A.thread h X) = A.W.up h (A.R.stored.orig X) := by
  apply (A.W.down_epic h (A.R.stored.orig X)).cancel.mp
  refine Eq.trans ?_ (A.W.down_up _ _).symm
  exact (Aperture.incl.map_seq (A.reduce h X) (A.thread h X)).symm.trans
    (congrArg Aperture.incl.map (A.thread_after ..))

variable {b : {x : ℝ // 0 < x}}

/-- On a wire, via the inclusions from widths b and d into e:
the slit insertions compose; and acting by the scalar of depth
d-b after insertion from width d is reduction followed by
insertion from width b. -/
theorem thread_pair (k : b ≤ d) (X : A.armor.B.N) :
    (A.broaden h).map (A.thread k X) ≫ₐ A.thread h X =
      A.thread (k.trans h) X ∧
    A.thread h X ≫ₐ
        (A.scalar e ((d : ℝ) - b)).app ((A.armor.eye e).eval X) =
      (A.broaden h).map (A.reduce k X) ≫ₐ A.thread (k.trans h) X := by
  have comp : (A.broaden h).map (A.thread k X) ≫ₐ A.thread h X =
      A.thread (k.trans h) X := by
    apply Aperture.faithful A.C e
    rw [AF.map_seq]
    exact (congrArg₂ Mor.seq (thread_up A k X) (thread_up A h X)).trans
      ((A.W.up_comp ..).trans (thread_up A (k.trans h) X).symm)
  refine ⟨comp, ?_⟩
  rw [← comp, ← Mor.seq_assoc, ← AF.map_seq, A.thread_after, A.broaden_scalar]
  exact (A.scalar _ _).natural _

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket
