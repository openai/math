module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BadgeReceipt

/-!
# Vehicle mixed sales

A lifted piece of cargo needs an invoice mixed against a unary
caller plate. Even a *root* of a lifted batch is fit to apply
the mixed hypothesis: it has the same width, is plain, and has
a unary badge on each layer.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

private lemma root_mark {D ι : Type} {s : Station I} {g : Heading D ι}
    (h : s.Adjusted) {p : Sheet B.N D} (f : MarkedFee s g p)
    (w : s.F.White p.tag.width)
    {Y : I → Tokens} (u : RootOf s Y p.box) :
    ∃ m, OrdMark s p.tag.width Y m ∧ RoleSpare s.U Y ∧
      Approaches s.U s.F (fun j => (Y j).width) p.tag.width := by
  have sub : ∀ᶠ j in s.U.f, Y j ⊆ p.box.use j :=
    u.mono fun _ ⟨k,r⟩ => r.subset.trans (p.box.subset_use _ k)
  have b := f.usage.spare.roleSpare.mono sub
  have e : Approaches s.U s.F (fun j => (Y j).width) p.tag.width := by
    apply f.approaches.congr
    filter_upwards [u, f.term] with j ⟨k,r⟩ t
    exact ((r.width).trans (t k).2).symm
  obtain ⟨m,d⟩ := f.marked
  exact ⟨m, d.ordRoot h f.toParcel w u, b, e⟩

namespace Passenger
variable (h : Passenger a i c) {p : Sheet B.N x.P.Yaw}
include h

lemma root_part (f : MarkedFee x.edict.st x.edict.head p) {Y}
    (u : RootOf v.st Y ((v.legacy i).sheet p).box) :
    v.Part x p.tag.width Y := by
  have d := (UFrame.eventually_prod _).mp u
  rw [h.wharf.uf] at d
  exact d.mono fun _ u => root_mark h.adjusted f (h.heading.bright f.live).1 u

lemma invoice [Bakery.Kit] (k)
    (ok : x.edict.program.ok p) (f : MarkedFee x.edict.st x.edict.head p) (b : Bool) :
    Invoice v.st (P.office k) ((v.legacy i).sheet p) b
      (P.loft k (c.fee.cut p.tag.yaw b)) where
  parcel :=
    let g := h.wharf.parcel (v.legacy i) ok.toParcel
    ⟨g.toClear, ⟨g.usage.toAllowed, g.usage.regular,
      Eventually.of_forall (fun _ _ _ => trivial), g.usage.spare⟩, g.bound⟩
  nonneg := (h.heading.bright f.live).1.nonneg
  raises := fun _ _ z => zone_ramp h.ramp f.live z
  free z b := by
    rw [← (h.month k).duo]
    exact fun A m w => ((h.month k).backed h.good h.lanes v.sight).free z b A m (widen_ord w)
  blend z A Y m w _ u fits b' :=
    (h.escort k).mixed _ _ _ _ z f.live A m Y w (h.root_part f u) fits b' b

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
