module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLift

/-!
# Return loops
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

open AlgebraicGeometry MeasureET ArithKit Site

variable {B : L.Base} [EtaleAnFacts]

namespace Return

variable {K : IntermediateField ℚ ℂ} [NumberField K]

omit [EtaleAnFacts] in
lemma undo {S : Site} {x y z : S.pt} (a : S.FPath x y) (b : S.FPath z y) :
    (a.trans b.symm).trans b = a := by simp [FPath.trans_assoc]

lemma there_walk (r : Route B) (hx) :
    (there r hx).trans (toComplex r.x hx).embedding.path = walk B r.path := by
  unfold there
  exact undo _ _

lemma inc (r : Route B) (hx) :
    EtSite.inc (d B) (there r hx) = RingHom.id qbar := by
  have e := inc_walk B r.path
  rw [← there_walk r hx, EtSite.inc_trans_embedding] at e
  exact RingHom.ext (fun z => (algebraMap qbar ℂ).injective (DFunLike.congr_fun e z))

lemma loop_there (r : Route B) (hx : r.z ∈ K) (σ : GK K) :
    (loop r hx σ).trans (there r (nf_le_qbar K hx)) =
      (there r (nf_le_qbar K hx)).trans (automorphism r.x hx σ).embedding.path := by
  unfold loop
  exact undo _ _

lemma gal (r : Route B) (hx : r.z ∈ K) (σ : GK K) :
    ArithKit.gal B (loop r hx σ) = σ.val := by
  have e := congrArg (EtSite.inc (d B)) (loop_there r hx σ)
  rw [EtSite.inc_trans, EtSite.inc_trans_embedding, inc] at e
  ext z : 1
  rw [ArithKit.gal, EtSite.gal_apply]
  exact DFunLike.congr_fun e z

omit [EtaleAnFacts] [NumberField K] in
lemma base_mem : (Route.base : Route B).z ∈ K := K.algebraMap_mem _

lemma there_base (hx) :
    there (Route.base : Route B) hx = FPath.refl (point B) := by
  unfold there
  rw [show (Route.base : Route B).path = .refl _ from rfl, walk_refl, startC_path]
  exact FPath.trans_symm _

lemma loop_base (σ : GK K) :
    loop Route.base base_mem σ = sectionGal B σ.val := by
  have e := loop_there (Route.base : Route B) base_mem σ
  rw [there_base,FPath.trans_refl,FPath.refl_trans] at e
  exact e

end Return
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
