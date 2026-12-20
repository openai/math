/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Curve

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [W.HasPi]
  {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A : I → C.Obj} {A' : I → HPrime → H.Obj}
  (α : ∀ i, q.Label W (A i) (A' i)) (hA : Legal A) (hA' : Legal A') (hα : Legal α)

namespace Port

def pi (B : I → q.Port H) (hB : Legal B) : q.Port H where
  atPrime j := Πₕ i, (B i).atPrime j
  legal₀ := by legal
  mod_at j := by
    rw [dim_pi _]
    vfocus_sum
    exact fun i => (B i).mod_at j

@[legal] theorem legal_pi : Legal (@pi G _ H t q) := by
  unfold pi
  legal

end Port

namespace Label

include hA hA' hα

def pi : q.Label W (Πₕ i, A i) (fun p => Πₕ i, A' i p) where
  raw := Bundle.pi (fun i => (α i).raw)
  port := Port.pi (fun i => (α i).port) (by legal)
  sensor s j := Hom.block (fun i => (α i).sensor s j)
  sensorsLegal := by legal

omit hA hA' hα in
@[legal] theorem legal_pi : Legal (@pi G _ C _ H t W q _) := by unfold pi; legal

theorem arrow_eval (i : I) :
    (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i) := by
  refine ⟨Bundle.arrow_eval (fun k => (α k).raw) i,
    (fun j => Hom.eval (fun k => (α k).port.atPrime j) i), by legal, fun s j => ?_⟩
  refine Hom.ext fun x => ?_
  rw [Hom.comp_apply, Hom.comp_apply]
  exact Hom.eval_block (g := fun k => (α k).sensor s j)

theorem arrow_single (i : I) :
    (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
      (fun p => Hom.single (fun k => A' k p) i) := by
  refine ⟨Bundle.arrow_single (fun k => (α k).raw) i,
    (fun j => Hom.single (fun k => (α k).port.atPrime j) i), by legal, fun s j => ?_⟩
  refine Hom.ext fun x => ?_
  rw [Hom.comp_apply, Hom.comp_apply]
  exact (Hom.block_single (f := fun k => (α k).sensor s j)).symm

end Label

instance : (q.curve W).HasPi where
  pi' := Label.pi
  legal_pi' := Label.legal_pi
  arrow_eval' := Label.arrow_eval
  arrow_single' := Label.arrow_single

end OAI.NumberTheory.RankCircuits.SQ.Correction
