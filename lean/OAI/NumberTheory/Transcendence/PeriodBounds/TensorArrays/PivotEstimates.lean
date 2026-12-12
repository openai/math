module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.EquationCounts
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Geometry
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series

/-!
# Hitting the strike

See JointLocality etc.; `push` as in `PeriodBounds.FlagTests.LatticeTracks` and `Schanuel.GHZ.Series`.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter Topology

variable (law : TabletCalculus)

section

variable {X : Type} [Fintype X] [DecidableEq X] (o : Wheel)

include law

private lemma gate (p : Tablet X) (a) (U : Matrix X X ℂ) (h) :
    equations o (p.push U h) a = equations o p a ∧
    stacked o (p.push U h) a = stacked o p a + o.t * Real.log (o.v U.det) := by
  have e : equations o (p.push U h) a = equations o p a := by
    unfold equations
    rw [p.push_pack, PP.push_cond]
  refine ⟨e, ?_⟩
  have k := (law.2.2.1.weights o _ p a).act U h
  change stacked o (p.push U h) a - equations o (p.push U h) a =
    stacked o p a - equations o p a + _ at k
  rw [e, sub_add_eq_add_sub] at k
  exact sub_left_inj.mp k

private lemma fixed (geo : GeneratorGeometry) : Fixed o X where
  matrix _ _ _ := add_comm ..
  blocks := blocks
  gate := gate law o
  cancel g a U h V k c hc := by
    intro W r
    have unit : IsUnit U.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp h)
    have inv (Y : Type) (M : Matrix X Y ℂ) :
        M = U⁻¹ * (U * M) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ unit, Matrix.one_mul]
    have eq : r.mat = U * (pivot g a W).mat := by
      change (U * g.mat) * probe a.inL + (c • (1 : Matrix X X ℂ) * (V * g.mat)) * probe a.inR =
        U * ((W * g.mat) * probe a.inR + g.mat * probe a.inL)
      have w : U * W = c • V := by
        dsimp only [W]
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ unit, Matrix.one_mul]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc U,
        ← Matrix.mul_assoc U, w, smul_mul, Matrix.one_mul, smul_mul, add_comm, Matrix.mul_assoc U]
    have e : r = (pivot g a W).push U h := Clay.gen_eq eq
    rw [eq]
    refine ⟨inv _ _, inv _ _, ?_⟩
    rw [e, geo.vol_push, geo.vol_push, add_sub_add_right_eq_sub]

end

section

variable {ι : Type} [Hot] (C : PriceSystem ι) (R : Reg ι)

private lemma push (X Y : Frame ι) (d : Bulk ι) (g : BoundedGenerator C.mood d X) (M h k) :
    (g.push Y M h k).scroll.lat C = (g.scroll.lat C).push Y M h := by
  rw [← Scroll.lat_push (k := k)]
  congr 1
  exact Scroll.ext fun i => OAI.NumberTheory.Transcendence.Schanuel.GHZ.pp_push _ _ (h i)

include law

private lemma generator (g : BoundedGenerator C.mood R.bulk R) :
    vol (g.scroll.lat C) = trim C.U (fun i => (C.wheel i).vol (g.gen i)) := by
  rw [law.on_briq]
  refine congrArg (trim C.U) (funext fun i => ?_)
  exact mul_div_cancel_left₀ _ (R.bulk.pos i).ne'

private lemma price (book : Run.Books C R.bulk) : Price C R where
  push := push C
  three := three law C R book
  opening g h a ha s c hc k hs := by
    let j := h.push R _ (fun i => .csmul_one (hc i)) (fun i => .csmul (k i) .one)
    have e : j.scroll.lat C = shift (h.scroll.lat C) (-s) :=
      (push C R R R.bulk h _ _ _).trans (AmbientLattice.push_cash _ h.dim c hc hs)
    rw [call_eq_gap, ← e, gap, sup_comm, ← law.on_opening C g j a ha,
      generator law C R, generator law C R, ← trim_sub]
    rfl

end

include law in
public theorem Laws.of_prerequisites (geo : GeneratorGeometry) (arrays : Run.ArrayLaw) :
    Laws where
  fixed o _ _ _ := Strike.fixed law o geo
  hot := law.1
  price _ C R := Strike.price law C R (arrays.books _ C R.bulk)

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike
