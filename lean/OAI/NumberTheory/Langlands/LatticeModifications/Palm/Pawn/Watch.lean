module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Tonnage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft

/-!
# Pricing both ports

For each active cell the flat and stacked ports are good. Both fit
a common air-space tide, obtained with the same receipts at every
fee read. Aligned leases transport the corresponding prices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]

abbrev sea := haze P.V P.lamp.ink

section

variable {X : ∀ i, P.sea.C i} {R S : ∀ i, Sb (X i)}

lemma swell (h : ∀ᶠ j in P.J.f, Subtle P.port P.sails
    (fun i => R ⟨j, i⟩) (fun i => S ⟨j, i⟩)) :
    P.sea.fuse.cut R ≤ P.sea.fuse.cut S := by
  apply (P.sea.cut_le ..).mpr
  rw [haze.cost_eq]
  exact P.calm h

lemma swell_eq (h : ∀ᶠ j in P.J.f, Both (p := P.sails) P.port
    (fun i => R ⟨j, i⟩) (fun i => S ⟨j, i⟩)) :
    P.sea.fuse.cut R = P.sea.fuse.cut S :=
  le_antisymm (P.swell (h.mono fun _ p => p.1)) (P.swell (h.mono fun _ p => p.2))

end

namespace Spine

variable {P} (t : Spine P)
variable {t} (c : Cell t)

namespace Cell

abbrev wire := P.sea.fuse.obj c.air

def mark (Q : ℕ → Plate P.sails) : Sb c.wire :=
  P.sea.fuse.cut (c.cut Q)

end Cell

namespace Pilot

variable {h : P.Fits b n} (H : t.Pilot h) {c} (k : c.On)
include H k

lemma crest {z} (hz : Tendsto c.load P.V.f (𝓝 z)) :
    Ballast.Crest (g := P.sea) P.J P.port c.w c.cut (fun d => d*z) where
  le l := P.swell ((l.and (H.totals k)).mono fun _ ⟨e, r⟩ => r.order e)
  sup R S := P.swell_eq ((H.totals k).mono fun j a => a.max (R j) (S j))
  inf R S := P.swell_eq ((H.totals k).mono fun j a => a.min (R j) (S j))
  depth R :=
    have e : Compat P.port P.sails.τ :=
      Eventually.of_forall fun i => (H.fold.base.furnished i).wr
    P.swell_eq ((H.totals k).mono fun j a => a.push (R j) e)
  fee q := by
    obtain ⟨_, l, p⟩ := q
    rw [haze.cost_eq]
    exact H.pricing k hz l p

lemma tide : Tide P.J P.port c.w c.mark := by
  obtain ⟨z, _, hz⟩ := H.tonnage c
  exact (H.crest k hz).tide

end Pilot
end Spine

/-! ## Ports -/

namespace Spine

variable {P} (t : Spine P)
variable {t} (c : Cell t)

namespace Cell

def hRoom (l) := P.sea.fuse.cut (P.lamp.room c.sheet l)

/-- Stacked vertical room. -/
def window (d : ℕ) (l : Bool) (i) : Sb (c.air i) :=
  (P.desk i.1).room (c.atRow d i.1) l i.2

def vRoom (d l) := P.sea.fuse.cut (c.window d l)

variable {c} {c' : Cell t}

def push (f : c.By c') : Mor c.wire c'.wire := P.sea.fuse.map (P.lamp.map f)

lemma push_id (c : Cell t) : push (c := c) (c' := c) (MX.id _ _) = aid _ := by
  exact P.lamp.toViewer.airMap_id P.warp.st _

end Cell

namespace Pilot

variable {h : P.Fits b n} (H : t.Pilot h) {c} {c' : Cell t}
include H

lemma hGood (k : c.On) : Ports.Good P.V c.hPort :=
  (H.rules k).good

lemma finite (k : c.On) : P.sea.Finite c.wire := by
  let M := Course.machine (x.machine m)
  have q := H.flat.sent.fluent.aboard.toFoundation
  obtain ⟨a, ha⟩ := (H.value k).swarm.rankBound q
  obtain ⟨b, hb⟩ := q.bound
  refine (haze.finite_iff ..).mpr ⟨b*a, ?_⟩
  filter_upwards [ha, hb] with i ha hb
  have r := q.furnished i
  exact le_of_eq_of_le (r.toGood.ν_eval (M.wire i (c.box i))) <|
    mul_le_mul hb ha (Bench.rank_nonneg ..) (r.unit_pos.le.trans hb)

lemma vGood (k : c.On) (d) : Ports.Good P.V (c.vPort d) where
  incl := P.swell ((H.row_rules k d).mono fun _ r => r.mono)
  deep := by
    let depth i := (P.lamp.lamp i).τ.app (c.air i)
    refine le_trans (P.sea.fuse.cut_push depth (c.window d false)).ge ?_
    exact P.swell ((H.row_rules k d).mono fun _ r => r.deep)
  finite := ((H.finite k).quot (Sb.proj_epic _)).sub (Sb.incl_monic _)

lemma reports (k : c.On) (l) :
    c.hRoom l = c.mark (fun _ => P.k c.y l) := by
  erw [Cell.mark, c.cut_h]
  exact ((H.rules k).airClaim_eq l (H.files k)).symm

variable {f : c.By c'} {d d' : ℕ}

lemma hPush (g : Tollbook c c' f) (l) :
    (Cell.push f).push (c.hRoom l) ≤ c'.hRoom l := by
  exact ((H.rules (g.row 0).src).pass_false_iff (H.rules (g.row 0).dst) f).mp g.pays l

lemma vPush (g : Toll c c' d d' f) (l) :
    (Cell.push f).push (c.vRoom d l) ≤ c'.vRoom d' l := by
  refine le_trans (P.sea.fuse.cut_push _ _).ge ?_
  apply P.swell
  filter_upwards [g.pays, H.row_rules g.src d, H.row_rules g.dst d'] with j t a b
  have q := t l _ _ a.auth b.auth
  rw [Bool.or_false] at q
  exact q

end Pilot
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
