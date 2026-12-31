module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Spine.Jib

/-!
# Valuing plates on the air side of a cell
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

abbrev sails := (P.desk 0).lamp

lemma stack {g : Course.Year I → Prop}
    (h : ∀ᶠ j in P.J.f, ∀ᶠ i in U.f, g ⟨j,i⟩) : ∀ᶠ y in P.V.f, g y := h

lemma calm {g : Course.Year I → ℝ} {r : ℝ}
    (h : ∀ᶠ j in P.J.f, Tendsto (fun i => g ⟨j,i⟩) U.f (𝓝 r)) :
    Tendsto g P.V.f (𝓝 r) :=
  fun _ e => P.stack (h.mono fun _ a => a.eventually e)

lemma tidal {g : ℕ → ℝ} {r : ℝ} (h : Tendsto g P.J.f (𝓝 r)) :
    Tendsto (fun y => g y.1) P.V.f (𝓝 r) :=
  fun _ e => P.stack ((h.eventually e).mono fun _ a => .of_forall fun _ => a)

variable [Serre.Available.{0}]

namespace Spine

variable {P} (t : Spine P)
variable {t} (c : Cell t)

namespace Cell

abbrev manifest (j) := Office.forms (x.machine m) (c.atRow 0 j).box

/-- The row versions of the manifest converted to a flat receipt. -/
def files : Receipts (Course.machine (x.machine m)) c.box :=
  fun i d =>
    let u := c.manifest i.1 i.2 d
    ⟨u.root,u.rest,u.fee⟩

/-- A vertical stack of plate valuations. -/
def cut (Q : ℕ → Plate P.sails) (i) : Sb (c.air i) :=
  (Q i.1).claim (c.manifest i.1) i.2


lemma cut_h (l : Bool) :
    c.cut (fun _ => P.k c.y l) = (P.lamp.rate c.sheet l).claim c.files := rfl

abbrev stack (d : ℕ) (l : Bool) (j : ℕ) : Plate P.sails :=
  P.υ j (P.yaw j d c.y) l

lemma stack_eq (d l j) : c.stack d l j = (P.desk j).rate (c.atRow d j) l := by
  unfold Office.rate
  rw [yaw]
  rfl

lemma cut_v (d l j i) :
    c.cut (c.stack d l) ⟨j,i⟩ = (P.desk j).room (c.atRow d j) l i := by
  change (c.stack d l j).claim _ _ = _
  rw [stack_eq]
  rfl

end Cell

namespace Pilot

variable {h : P.Fits b n} (H : t.Pilot h) {c} (k : c.On)
include H k

lemma manifests :
    ∀ᶠ j in P.J.f, Receipts.Valid U (c.manifest j) :=
  (H.row_rules k 0).mono fun _ r => r.auth

lemma files : Receipts.Valid P.V c.files := by
  refine P.stack ((H.manifests k).mono fun j g => g.mono fun i z d => ?_)
  exact ⟨(z d).principal,(z d).rest,(z d).mint⟩

lemma totals :
    ∀ᶠ j in P.J.f, Reckoning P.port P.sails c.w (c.manifest j) := by
  filter_upwards [H.row_value k 0,H.manifests k] with j v r using H.reckon v.swarm r

end Pilot
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
