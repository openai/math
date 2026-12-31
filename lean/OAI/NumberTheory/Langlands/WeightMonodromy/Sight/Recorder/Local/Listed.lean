module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Listing.BuilderCell
public import OAI.NumberTheory.Langlands.StageRegister
public import OAI.NumberTheory.Langlands.LocalMark
public import OAI.NumberTheory.Langlands.Win.Room.RoomCopy
public import OAI.NumberTheory.Langlands.LMS.Stage.ColumnPack

/-!
# The listed cabinet in a recorder

Cabinet windows as a graded copy on register windows (in fact, identification).
Signals by atlas ray specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Arrows Rows LMS EN

namespace Recorder.Local

open Geometry.Langlands

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ} {U : Stage C n}
    {ρ : ℝ} {R : Recorder U ρ} {i : I} [Env] [LiftGeo.SolidAPI]
    {p : ℕ} [Fact p.Prime]
    [RecognitionAPI.{0}] [AtlasTheory] [AtlasTheorem]
    (D : R.Local i p)
    (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]

local notation "Σ'" => Ω × Ξ
local notation "B" => Recorder.back R (Σ')
local notation "j" => Row.blockFrame B rfl
local notation "cb" => cab D Ω Ξ

variable (Q : U.hall i (Row.block (R.back (Ω × Ξ)) rfl))

def copy : Win.Copy (Cabinet.sys cb)
    (((U.table (Row.grade B)).stationary).clock i (Row.block B rfl)) :=
  Q.isoCopy (show (cb).X ≃o Q from U.see j Q)
    (cb).X.mass (R.register _).unit
    ((U.link _).asRoom_zero j Q) ((U.link _).asRoom_shift j Q)
    (fun y => ((U.link _).rk_asRoom j Q y).trans (by rw [R.dim_back, one_mul]; rfl))

theorem lift_copy (w x) :
    Q.lift ((D.copy Ω Ξ Q).map w x) = U.see j Q x.val.val :=
  (Q.lift_isoCut (o := (0 : (cb).X)) ·) (U.see j Q)
    ((U.link _).asRoom_zero j Q) ((U.link _).asRoom_shift j Q) w x

variable [AtlasPrismTheorem]

def listed (sm : SmoothingAPI.{0}) :
    Listing i (Cabinet.signals cb) (U.table _).stationary (R.register (Σ')) where
  page := D.copy Ω Ξ Q
  gate e w x := by
    apply Q.lift_inj
    let e' := e.prodCongr (.refl Ξ)
    let a := (R.register (Σ')).gate e'
    have ha : (j).mapIso j a = R.rowIso (Σ') e' := R.mapIso_gate _ _
    rw [D.lift_copy]
    exact (U.see_act j Q a _ x.val.val (D.lift_copy Ω Ξ Q w x)).trans
      (by rw [ha]; rfl) |>.symm
  slice _ _ P z t {_ _} h := by
    apply Q.lift_inj
    rw [D.lift_copy]
    exact D.mark_asRoom sm (U.link _) j Q P z t h

end Recorder.Local
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
