module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Motor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Laws
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Retail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra.Inflate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill.Works

/-!
# Price estimate from motors
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF _root_.Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open scoped TensorProduct Matrix.Norms.Elementwise
open Paint Reflect Costume Pricing Disc PlusSt PlusSt Tube Index Axle

variable {p : ℕ}[Fact p.Prime]
variable {L : Type}[NontriviallyNormedField L][LocalFld L][IsUltrametricDist L][NormedAlgebra ℚ_[p] L]
variable {I : Type}[Fintype I][DecidableEq I]
variable [Theory]{k a : ℕ} {sharp : Bool} {c : I → Shade} {v : Gp p → Tape I L}

namespace Motor

variable (M : Motor k a sharp c v)

private lemma inflate_t :
    inflate (I := I) (L := L) (p := p) (R := Poly p) (tL p L ^ k • 1) = axleT p ^ k •1 := by
  rw [show tL p L = dew ℚ_[p] L (axleT p) from rfl, ← map_pow,
    inflate_scale, map_one]

private def mill : Mill p (Cells I L) k where
  blade := inflate M.blade
  back := inflate M.back
  front := by rw [← map_mul, M.front, inflate_t]
  rear := by rw [← map_mul, M.rear, inflate_t]
  frob := fine p M.frob
  mon := fine p M.mon
  unit := M.unit.map _
  phi := by rw [inflate_dye, show dye L _ = phiL p L from rfl, M.phi, map_mul, inflate_left]
  diff := by rw [inflate_linear, show (PlusSt.diff p).baseChange L = diffL p L from rfl, M.diff, map_neg, map_mul, inflate_left]

private lemma root : M.mill.Root (fun g => dress p (v g)) := by
  filter_upwards [M.galois] with g h
  obtain ⟨A, e, b, t⟩ := h
  refine ⟨fine p A, ?_, ?_⟩
  · change _ * (inflate M.blade).map _ = _
    rw [inflate_dye, show dye L _ = galoisL p L g from rfl, ← inflate_left, ← map_mul, e]; rfl
  · intro n ε pos
    obtain ⟨D, k, q⟩ := approx_rotation p (v g) b t n pos
    exact ⟨D, k, fun i j => congrFun (q j) i⟩

variable [Theta][Divisors]

private def splitMill : M.mill.Split a sharp (fun i => c i.1) where
  weight i := M.weight i.1
  small _ := M.small _
  palette i := M.palette i.1
  phase _ := M.phase _
  ref := inflateU M.ref
  basis := inflateU M.basis
  fixed := by
    filter_upwards [M.fixed] with j h
    apply Units.ext
    rw [cross_val, inflateU_val, inflate_dye, h]
  split := by
    change (inflate M.blade).map _ * _ = _
    rw [inflateU_val, inflateU_val, inflate_dye, ← map_mul, M.split, map_mul]
    congr 1
    simp only [glassBead, ← map_pow]
    exact inflate_diag (fun i => bead p a ^ M.weight i)
  U := inflateU M.U
  V := inflateU (cross (algebraMap _ _) M.V)
  Z := inflateU M.Z
  factor := by rw [M.factor, map_mul, map_mul]
  upper i j e := by rw [inflateU_val, inflate_apply, M.upper _ _ e, map_zero]; rfl
  lower i j e := by rw [← map_inv, inflateU_val, inflate_apply, M.lower _ _ e, map_zero]; rfl
  safe := inflateU_safe M.safe
  grade := inflateU_block M.grade
  block := by
    apply inflateU_block
    constructor <;> intro i j e
    · rw [cross_val, Matrix.map_apply, M.block.front _ _ e, map_zero]
    · rw [cross_inv_val, Matrix.map_apply, M.block.rear _ _ e, map_zero]

open Studio Store
include M in
theorem works [WittData][TLaws][LExt.Theory p][Laws][Digit.PeriodAPI]
    {ι : Type}[Fintype ι]{dim : ι → ℕ} {f : Frame p dim L}
    (ha : 0 < a) (flow : Flow p) {q : ℝ} (pos : 0 < q)
    (w : Wired f (fun i : Cells I L => c i.1) (fun g => dress p (v g)) q) :
    Works Venue.Physical f k sharp :=
  M.mill.works flow M.splitMill ha M.root pos w

end Motor

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
