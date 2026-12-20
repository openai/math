/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Dock
public import OAI.NumberTheory.RankCircuits.Crystal.Chauffeur
public import OAI.NumberTheory.RankCircuits.Glaze.Chain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena
set_option synthInstance.maxSize 4096
section
variable (z : Archive)

/-- Forward, from top Sharp to High. -/
def forward : z.Z.Drop z.High :=
  z.Zdrop.flank (f := fun x => x) ⟨fun _ _ => rfl,monotone_id,fun _ => rfl⟩ z.embeds_into

lemma forward_eq (x) : z.forward x = z.into (z.Zdrop x) := rfl

variable {z} {x : z.Z.Pt}

lemma forward_driveAux [z.Ukulele] {A} (m : z.InBudget A) (h : NF.Full A) (p : x.Fits gS) :
    z.forward (z.driveAux A x) = z.atop A (z.forward x) := by
  rw [forward_eq,z.Zdrop_driveAux A p]
  exact z.into_beneath m h _

end
variable (z : Archive)
variable {A : ActorMat z.E}

lemma actor_inBudget (h : Varnish z.E A) : z.InBudget (awaken z.E A) := by
  trop [(h.1.clone (awaken_clone _)).price,NF.price_nonneg (awaken z.E A)]


lemma atop_actor [z.Ukulele] (h : Varnish z.E A) (x : z.High.Pt) :
    z.atop (awaken z.E A) x = z.stageOp hiSlot A x := by
  have e (y : z.High.Pt) : z.atop (awaken z.E A) x ≤ y ↔ z.stageOp hiSlot A x ≤ y := by
    have a := Obj.leak_eq_owe (V := z.High) (W := z.High) (z.stagePilot hiSlot A) rfl x y
    rw [z.stagePilot_hom (by trop) h, ← z.owe_atop (z.actor_inBudget h)
      ((awaken_clone _).full h.2.1)] at a
    simpa using! (congrArg (· = 0) a).to_iff
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

lemma forward_actor [z.Ukulele] (h : Varnish z.E A) {x : z.Z.Pt} (p : x.Fits gS) :
    z.forward (z.driveActor A x) = z.stageOp hiSlot A (z.forward x) :=
  (forward_driveAux (z.actor_inBudget h) ((awaken_clone _).full h.2.1) p).trans (z.atop_actor h _)

end OAI.NumberTheory.RankCircuits.Archive
