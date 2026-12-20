/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Fill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly
open scoped Tally
variable {P} {B : Basin R}

namespace Order

variable (O : P.Order B) (Y : B.Pt)

theorem mix_sum : ∑ i, O.mix i = 2*(O.A*O.D) := by
  rw [two_mul]
  change _ = O.A * (∑ i, O.w i * mass (O.z i)) + (∑ i, O.w i) * O.D
  focus_sum; intro i; unfold mix; ring

theorem radii (X : B.Pt) :
    O.Radius X = O.Radius Y + O.A*O.D*dist Y X ^ 2 -
      Lmix Y X O.A O.D O.w O.z O.F := by
  rw [show O.A*O.D = (∑ i, O.mix i) / 2 by rw [O.mix_sum]; ring]
  unfold Radius Lmix
  focus_sum; intro i; rw [dist_comm X]; unfold br mix; ring

theorem bridge : O.Paired = O.Radius Y - Qpair Y O.w O.z O.F := by
  have l : O.Radius Y / 2 = ∑ i, ∑ j, O.pair i j * dist Y (O.F i) ^ 2 / 4 := by
    unfold Radius; focus_sum; intro i
    rw [← O.row]; focus_sum; intro j; ring
  have r : O.Radius Y / 2 = ∑ i, ∑ j, O.pair i j * dist Y (O.F j) ^ 2 / 4 := by
    rw [l, Finset.sum_comm]
    focus_sum; intro i; focus_sum; intro j; rw [O.pair_comm]
  nth_rw 1 [←add_halves (O.Radius Y)]
  nth_rw 1 [l]
  rw [r]
  unfold Paired Qpair
  focus_sum; intro i; focus_sum; intro j
  unfold br pair; ring

theorem rooted {X H J} (p : O.Wins X H J) :
    O.m * (O.A*H + O.D*J) + O.A*O.D*dist Y X ^ 2 -
      Lmix Y X O.A O.D O.w O.z O.F + Qpair Y O.w O.z O.F ≤ O.bank := by
  rw [Wins,O.radii Y,O.bridge Y] at p
  unfold bank
  cash only [p]

end Order

private theorem br_other (Y X : B.Pt) : br Y X Y = 0 := by rw [br_comm,br_self]

private theorem neg (z : ι → ℝ) : mass (-z) = mass z := by simp [mass]

theorem doublet (bg : R.BG) {s : ℝ} (eq : B.rate = P.ρ*s)
    {W} (v : Permits C W) (L : Pole ι) (Y : B.Pt) :
    Doublet Y (Bid (pigment C.E) P.Reg P.spot W L) (P.spot W) (P.Energy s L) := by
  intro I _ w z F h p m A D plus minus nn mp ac bc ap dp
  let O : P.Order B := {
    I := I ⊕ I
    s := s
    L := L
    W := W
    w := Sum.elim w w
    z := Sum.elim z (fun i => -z i)
    m := m
    F := Sum.elim F (fun _ => Y)
    h := Sum.elim h p
    valid := v
    scale := eq
    positive := mp
    nn := by rintro (i|i) <;> exact nn i
    mirror := ⟨Equiv.sumComm _ _,by rintro (i|i) <;> rfl,by rintro (i|i) <;> simp⟩
    mass_pos := by simpa [ac,two_mul] using ap
    total_pos := by simpa [bc,two_mul,neg] using dp
    offers := by rintro (i|i); exact plus i; exact minus i
  }
  obtain ⟨X,H,J,a,b,t⟩ := O.fill bg
  refine ⟨X,H,J,a,b,?_⟩
  have e : O.A = A := by simp [Order.A,O,ac,two_mul]
  have d : O.D = D := by simp [Order.D,O,bc,two_mul,neg]
  have r := O.rooted Y t
  rw [e,d] at r
  simpa [Order.bank,Lmix,Qpair,O,br_self,br_other,mul_add,Finset.sum_add_distrib] using r
