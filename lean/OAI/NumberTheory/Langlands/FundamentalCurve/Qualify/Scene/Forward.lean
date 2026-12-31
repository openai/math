module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Approx
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Forward action through seeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v)

variable {Z Z' : Gate L} {f} (hf : Compat t Z Z' f) [LengthComplete R.G]
include s hf

theorem stair_forward (g) :
    f.push (stair t Z g) ≤ stair t Z' g := by
  have l := Tape.Valid.trivial_label Unit t
  cases hf with
  | res w le => exact (l.slot_res_push s.valid w le g).le
  | rad I hp le =>
    rw [Mor.push_le_iff]
    exact (l.slot_rad_pull s.valid hp I le g).ge
  | keep _ k => exact k.step g

variable {A : R.N}

theorem draw_forward (a : SeedExpr D A) : ∀ᶠ i in s.F,
    ((R.ofN (A ⊗ₒ C)).gen ◁ₐ f).push (s.draw Z a i) ≤ s.draw Z' a i := by
  induction a with
  | sup _ _ h k =>
    filter_upwards [h, k] with i h k using (Mor.push_sup ..).trans_le (sup_le_sup h k)
  | inf _ _ h k =>
    filter_upwards [h, k] with i h k
    exact le_inf ((Mor.push_mono _ inf_le_left).trans h) ((Mor.push_mono _ inf_le_right).trans k)
  | leaf x =>
    cases x with
    | jet Y h => exact s.forward hf h
    | fixed X =>
      apply Eventually.of_forall
      intro
      change Mor.push _ (cyl t C Z X) ≤ cyl t C Z' X
      rw [cyl, cyl, ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push]
      exact (Sb.tensor_mono le_rfl le_top).trans_eq (Sb.tensor_top ..)
    | step g =>
      apply Eventually.of_forall
      intro
      change Mor.push _ ((tLeft _).sub (stair t Z g)) ≤
        (tLeft _).sub (stair t Z' g)
      rw [← Sb.top_tensor, Sb.push_tensor, Mor.aid_push, ← Sb.top_tensor]
      exact Sb.tensor_mono le_rfl (s.stair_forward hf g)

variable {s}

theorem Seen.forward {e d : Expr D A} {x y}
    (h : s.Seen Z e x) (k : s.Seen Z' d y)
    (app : ∀ ε : ℝ, 0 < ε → ∃ a, s.δ Z e (ext a) < ε ∧ s.δ Z' d (ext a) < ε) :
    ∀ᶠ i in s.F, ((R.ofN (A ⊗ₒ C)).gen ◁ₐ f).push (x i) ≤ y i := by
  let g := (R.ofN (A ⊗ₒ C)).gen ◁ₐ f
  suffices ∀ᶠ i in s.F, gap (g.push (x i)) (y i) ≤ 0 from
    this.mono fun _ hi => gap_nonpos.mp hi
  refine exactify _ fun ε he => ?_
  obtain ⟨a, ea, da⟩ := app _ (half_pos he)
  filter_upwards [h.dist_eq (s.seed Z a), k.dist_eq (s.seed Z' a), s.draw_forward hf a] with i u v w
  refine (gap_triangle _ (g.push (s.draw Z a i)) _).trans ?_
  rw [← add_halves ε]
  apply add_le_add
  · exact (g.gap_push ..).trans ((gap_le_rdist ..).trans (u.trans_le ea.le))
  · exact (gap_mono_left w _).trans ((gap_le_rdist ..).trans
      (((dist_comm ..).trans v).trans_le da.le))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
