module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Seen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Local
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Gap

/-!
# Padding seeds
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

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

variable {B : R.N} (p : Pad (R.ofN A) (R.ofN B))

theorem draw_pad (a : SeedExpr D A) : ∀ᶠ i in s.F,
    (p.out t C Z).pad (s.draw Z a i) = s.draw Z (p.seed a) i := by
  let q := p.extend (R.ofN C)
  induction a with
  | sup _ _ a b =>
    filter_upwards [a,b] with i a b
    exact ((p.out t C Z).scales.sup _ _).trans (congrArg₂ _ a b)
  | inf _ _ a b =>
    filter_upwards [a,b] with i a b
    exact ((p.out t C Z).scales.inf _ _).trans (congrArg₂ _ a b)
  | leaf x =>
    cases x with
    | fixed X =>
      apply Eventually.of_forall
      intro
      exact (q.coeff (C := slot t Z) _).trans
        (congrArg _ (p.coeff (C := R.ofN C) X))
    | jet Y h => exact (s.nat Z p h).mono fun _ e => e.symm
    | step g => exact Eventually.of_forall fun _ => q.tail (slot t Z) (stair t Z g)

variable [GermSpecAPI]

theorem δ_pad (e d : Expr D A) :
    s.δ Z (p.expr e) (p.expr d) = s.δ Z e d * p.rank := by
  unfold δ
  rw [p.d_expr, mul_assoc]

variable {s Z}

theorem Seen.pad {e : Expr D A} {x} (h : s.Seen Z e x) :
    s.Seen Z (p.expr e) (fun i => (p.out t C Z).pad (x i)) := by
  intro ε he
  obtain ⟨η, hp, sm⟩ := exists_pos_mul_lt he p.rank
  rw [mul_comm] at sm
  obtain ⟨a, ea, xa⟩ := h _ hp
  refine ⟨p.seed a, ?_, ?_⟩
  · rw [p.ext_seed, s.δ_pad]
    exact (mul_le_mul_of_nonneg_right ea.le p.nonneg).trans_lt sm
  · filter_upwards [s.draw_pad Z p a, xa] with i eq d
    rw [← eq, Pad.dist_pad]
    exact (mul_le_mul_of_nonneg_right d.le p.nonneg).trans_lt sm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
