module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.MeasureTheory.Langlands.Accrues

/-!
# Surface input associated to a threshold sample
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet} {P : F.Plan A} {δ : ℝ}

namespace Sampler

open MeasureTheory.Langlands

variable (σ : Sampler P δ) (h : F.Sound) (w : σ.Sample)

def pick (i : P.ι) : P.Ω i := (w i).1
abbrev source : Shape K := P.shape (σ.pick w)
abbrev cell (i : P.ι) : Shape K := P.cell i (σ.pick w i)
abbrev cutAt (i) : (F.slot (σ.cell w i)).Cut A := σ.cut i _ (w i).2

theorem partition : (σ.source w).Partition (σ.cell w) :=
  P.side.partition_join (fun i => σ.valid.side i _) (fun _ _ n => σ.valid.apart n _ _)

theorem reg (i) : (σ.cell w i).Regular := σ.valid.reg i _

theorem mass : (σ.source w).mass = P.c := by
  rw [(σ.partition w).mass_eq]
  exact Finset.sum_congr rfl fun i _ => σ.valid.mass i _

include h in
theorem active : (σ.source w).Active :=
  ⟨h.regular_join _ _ (σ.reg w), σ.mass w ▸ σ.valid.mass_pos⟩

theorem weight (i) : (σ.source w).weights (σ.cell w) i = fraction P i := by
  rw [Shape.weights, σ.mass]
  exact congrArg (· / P.c) (σ.valid.mass i _)

include h

theorem split : Split (F.slot (σ.source w)) (fun i => F.slot (σ.cell w i))
    (F.proj (σ.partition w)) (fraction P) := by
  rw [← funext (σ.weight w)]
  exact h.split _

def x : (F.slot (σ.source w)).Cut A := (σ.split h w).fuse (σ.cutAt w)
def y : F.board.Flag A := F.resp (σ.x h w)
def draw : P.Draw := ⟨σ.pick w, σ.x h w⟩

theorem proj (i) :
    (F.proj (σ.partition w) i).cut (σ.x h w) = σ.cutAt w i :=
  (σ.split h w).cut_fuse _ _

theorem rank : rk (σ.x h w) = ∑ i, fraction P i * rk (σ.cutAt w i) := by
  rw [(σ.split h w).rk_eq]
  simp_rw [σ.proj]

theorem mean : (σ.y h w).mean = rk (σ.x h w) :=
  h.mean_resp (σ.active h w) _
theorem range : (σ.y h w).InRange 0 1 :=
  h.range_resp (σ.active h w) _

omit h

def fees : ℝ := ∑ i, σ.cost i (w i).1 (w i).2
def allowance : ℝ := σ.fees w + 2 * P.c * (σ.source w).otherMass

theorem fees_nonneg : 0 ≤ σ.fees w :=
  Finset.sum_nonneg fun i _ => EReal.coe_nonneg.mp
    (((F.fee _).bill_nonneg _).trans (σ.bill i (w i).1 (w i).2))

theorem allowance_nonneg : 0 ≤ σ.allowance w :=
  add_nonneg (σ.fees_nonneg w) (mul_nonneg (mul_nonneg (by norm_num)
    σ.valid.mass_pos.le) (σ.source w).otherMass_nonneg)

theorem expected_d : σ.p.expect (fun v => (σ.source v).otherMass) = P.d := by
  simp_rw [(σ.partition _).otherMass_eq]
  refine (σ.p.expect_sum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (σ.coord i (fun a _ => (P.cell i a).otherMass)).trans (by simp)

theorem budget : σ.p.expect σ.allowance ≤ P.budget := by
  unfold allowance fees
  rw [σ.p.expect_add, σ.p.expect_const_mul, σ.expected_d, σ.p.expect_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
  rw [σ.coord]
  exact (P.law i).expect_mono fun a _ => σ.rent i a

include h in
theorem fuel : F.fuel (σ.x h w) ≤ ↑(σ.allowance w) := by
  have f := h.toSlotLaw.bill_le_proj (σ.partition w) (σ.active h w).reg
    (σ.reg w) (σ.x h w)
  simp_rw [σ.proj, σ.mass] at f
  have eq : σ.allowance w = σ.fees w + P.c * (σ.source w).otherMass +
      P.c * (σ.source w).otherMass := by unfold allowance; ring
  rw [Surface.fuel, σ.mass, eq, EReal.coe_add, EReal.coe_add]
  refine add_le_add (f.trans (add_le_add ?_ le_rfl)) le_rfl
  rw [fees, ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ => σ.bill _ _ _

end Sampler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
