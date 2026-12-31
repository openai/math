module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.RoundRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Cash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Prism


/-!
# Presenting the badge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

open Sum Board
variable {J : Type} [Fintype J]

namespace Coin
variable (C : Coin T J)

private lemma single {j} (h : Quiet (C.pin j)) :
    Board.Single (C.pin j).layout (C.pin j).k where
  pos := by
    obtain ⟨i,_⟩ := (Eventually.of_forall (f := later) fun _ ↦ True.intro).exists
    rw [← h.fixed i]; exact (C.pin j).pos i
  w := h.fixed
  one := by simp [Chip.layout,C.false_pin,spread]
  free _ := h.nopay

open Rule

lemma striped [StripeReturn R] : Striped C.badge.stitch := by
  change Striped ((C.board.pair C.board).eval (C.bridge inl inr))
  let a i j := (C.pin j).layout i
  let S := {j | Quiet (C.pin j)}
  have f : Free (fun i ↦ Sum.elim (a i) (a i)) (zone S S) := by
    rintro i (j | j) h <;> exact Quiet.nopay h
  have both := Board.Good.pair (a := fun i ↦ Sum.elim (a i) (a i)) C.good C.good
  have on j k : (cable (d := T.d) (inl j) (inr k) fun _ ↦ C.cross j k).On (zone S S) := by
    by_cases e : C.cross j k = 0
    · rw [e,cable_zero]; exact On.top
    · apply On.cable
      · exact C.quiet e
      · exact C.quiet' e
  rw [bridge,both.eval_infs f _ (fun j ↦ .infs fun k _ ↦ on j k)]
  refine Striped.infs _ fun j ↦ ?_
  rw [both.eval_infs f _ (on j)]
  refine Striped.infs _ fun k ↦ ?_
  by_cases e : C.cross j k = 0
  · rw [e,cable_zero,Board.top]; exact .top
  · exact C.good.striped C.good (C.single (C.quiet e)) (C.single (C.quiet' e)) _

end Coin

lemma medal [StripeReturn R] (T : System t) :
    ∃ B : Badge (palette T), B.Sound (scene T) (meter T) := by
  obtain ⟨C,h⟩ := issue_coin T
  exact ⟨C.badge,
    { one := C.one
      pos := C.scale_pos
      sub := fun m ↦ C.sub m
      iso := C.iso
      pair := fun m n ↦ C.pair m n
      le := fun m ↦ C.le m
      meet := fun m ↦ C.meet m
      approx := C.striped
      rank := fun m w f σ hσ ↦ Round.rank ⟨m,w,f,σ,hσ⟩ h }
  ⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
