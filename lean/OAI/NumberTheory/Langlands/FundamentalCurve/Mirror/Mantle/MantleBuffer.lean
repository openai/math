module
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Buffered
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.Feeder
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Jacket
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Valid.Vendor

/-! Mantle buffers for mixed pricing. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured N] [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]


open Filter
variable {L : Type} [AddCommGroup L]

namespace Mantle

variable (a : Mantle L s)

/-- Passive B width and A horizontal mean cross. -/
def overlap (x : L) (Z : M.Sq s.w.pos) :=
  ∑ i, rk (s.sector i) * (M.eval (s.mean i) Z * (a.tile i).q x)

omit [Measured N] [LengthComplete C] [Abel N] [Division] [TorsionData] [UnaryLaws] in
private lemma len (i : s.ι) : len C (a.room.piece i) = rk (s.sector i) := by
  rw [← a.sector]
  exact (a.room.rk_sector i).symm

omit [LengthComplete C] in
private lemma wide (H : S.Laws) (x : L) :
    (a.room.ribbon x).Tests (fun c K k => s.Quote (fun i => k + (a.tile i).q x) c K) := by
  have pos : ∀ᶠ d : ℤ in atTop, ∀ i, 0 < d + (a.tile i).q x :=
    eventually_all.mpr fun i => (eventually_gt_atTop (- (a.tile i).q x)).mono (fun _ _ => by omega)
  filter_upwards [pos] with d hd
  have cnt : ∀ᶠ n : ℕ in atTop, ∀ i, d + (a.tile i).q x < n :=
    eventually_all.mpr fun i =>
      (eventually_gt_atTop (d + (a.tile i).q x).toNat).mono (fun _ _ => by omega)
  obtain ⟨n,hn⟩ := eventually_atTop.mp cnt

  refine ⟨n,fun {J} _ {z} hz hj => ⟨fun _ hf =>
    a.room.detect hz (hn _ hj) hf, ?_⟩⟩
  refine (a.valid.sample H (fun i => a.feed i x d 0) z (fun i => ?_) ?_).2
  · have r : ((a.tile i).roll x d 0).Reads z :=
      fun _ hf => (a.tile i).roll_detect hz (hn _ hj i) hf
    rw [r.rk]
    exact (a.tile i).roll_mass (hd i) _
  · rw [a.room.mass hd,a.room.len_sum,Finset.mul_sum,Mosaic.total,← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [a.len,← add_mul]; rfl)


lemma buffered [Random.API] [PhaseLaws] [TorsionLaws] (H : S.Laws) (x : L) (Z) :
    s.Buffered Z (a.room.degree x) (a.overlap x Z) := by
  obtain ⟨v,hv,ht,hf,g⟩ := (a.room.full x).buffer (a.wide H x)
  refine ⟨v,hv,ht,hf,fun n => ?_⟩
  obtain ⟨c,K,k,e,h⟩ := g n
  refine ⟨c,K,k,e,h.reg,le_of_eq ?_⟩
  refine Eq.trans ?_ (congrArg (fun x : M.Sq s.w.pos => M.eval x Z) h.price.symm)
  rw [a.valid.formula H,M.sum_eval,M.sum_eval,LinearMap.sum_apply,
    LinearMap.sum_apply,Finset.mul_sum,overlap,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [M.smul_eval,LinearMap.smul_apply,smul_eq_mul]
  ring

end Mantle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
