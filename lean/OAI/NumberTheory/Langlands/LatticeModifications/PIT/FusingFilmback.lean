module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Recast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake

/-!
# Office-level filmback

Retake the office along an arbitrary map of years. Viewer must
be obtained literally by pullback; rates may differ, but should
match (in fog) at the sheets in question. Gives reader comparisons
for repetitions; also ingredients for sampling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

variable {I J D D' : Type} {M : Machine I}
variable {o : Office M D} {s : Station I}
variable {x y : Sheet M.N D} {t u : Entry J D'}

theorem Office.Rules.port_sends [Serre.Available.{0}]
    (hx : o.Rules s x) (hy : o.Rules s y) {f : MX M x.box y.box}
    (g : (o.lease s).pass false x y f) :
    (o.ports x).Sends s.U (o.ports y) (o.map f) :=
  ⟨(hx.pass_false_iff hy f).mp g false, (hx.pass_false_iff hy f).mp g true⟩

namespace Filmback

variable (p : J → I)

abbrev plates {a : Lamps M} (P : Plate a) :
    Plate (M := M.retake p) (fun j => a (p j)) := fun j => P.cut (p j)

abbrev slip {j} (r : Slip M (p j)) : Slip (M.retake p) j :=
  ⟨r.root, r.rest, r.fee⟩

theorem slip_valid {j} {r : Slip M (p j)} {X}
    (h : r.Valid X) : (slip p r).Valid X :=
  ⟨h.principal, h.rest, h.mint⟩

abbrev receipts {a : Batch M.N} (r : Receipts M a) :
    Receipts (M.retake p) (fun j => a (p j)) :=
  fun j k => slip p (r (p j) k)

/-- Compatibility by construction (no valid hypothesis). -/
theorem claim {a : Batch M.N} {l : Lamps M} (P : Plate l) (r : Receipts M a) :
    (plates p P).claim (receipts p r) = fun j => P.claim r (p j) := rfl

abbrev cell (x : Sheet M.N D) (t : Entry J D') :
    Sheet (M.retake p).N D' :=
  ⟨fun j => x.box (p j), t⟩

structure Print (o : Office M D) (p : J → I) (D' : Type) where
  st : Station J
  duo : Duplex (M := M.retake p) (fun j => o.lamp (p j)) D'

namespace Print

variable {p} (e : Print o p D')

abbrev office : Office (M.retake p) D' :=
  ⟨⟨fun j => o.lamp (p j), fun j => o.mask (p j)⟩, e.duo⟩

abbrev lease := e.office.lease e.st

abbrev recut (x : Sheet M.N D) (t : Entry J D') :
    Ports.Recut ((o.ports x).pull p) :=
  ⟨fun k => e.office.room (cell p x t) k⟩

abbrev Fresh (x : Sheet M.N D) :=
  Receipts.Valid e.st.U (receipts p (Office.forms M x.box))

variable [Serre.Available.{0}]

abbrev reader := e.office.reader e.st.U

/-- The reader at this cell is observed by good ports,
matching the original ports through fog of the retaken years.
Matching is needed only if original forms are still valid. -/
structure Pose (x : Sheet M.N D) (t : Entry J D') : Prop where
  rules : e.office.Rules e.st (cell p x t)
  agrees : e.Fresh x → (e.recut x t).Agrees e.st.U

variable {e}

theorem pose_of_claim (h : e.office.Rules e.st (cell p x t))
    (a : ∀ r : Receipts _ (cell p x t).box, Receipts.Valid e.st.U r → ∀ k,
      (e.duo.cut t.yaw k).airClaim e.st r =
        (plates p (o.rate x k)).airClaim e.st r) :
    e.Pose x t := by
  refine ⟨h, fun f => ⟨?_, ?_⟩⟩
  · exact (h.airClaim_eq false f).symm.trans (a _ f false)
  · exact (h.airClaim_eq true f).symm.trans (a _ f true)

theorem pose (h : e.office.Rules e.st (cell p x t))
    (a : ∀ k, e.duo.cut t.yaw k = plates p (o.rate x k)) :
    e.Pose x t :=
  pose_of_claim h (fun _ _ k => by rw [a])

abbrev Repeats (e : Print o p D') (s : Station I) :=
  Tendsto p e.st.U.f s.U.f

variable (r : e.Repeats s)

include r in
omit [Serre.Available] in
theorem Repeats.fresh (hx : o.Rules s x) : e.Fresh x :=
  (r.eventually hx.auth).mono fun _ h _ => slip_valid p (h _)

namespace Repeats

abbrev reindex : e.st.U.Reindex s.U := ⟨p, r⟩

abbrev af : AF (o.reader s.U).heart.C e.reader.heart.C :=
  echo r.reindex o.ink

theorem scales : r.af.Scales 1 :=
  echo_scales _

def iso (hx : o.Rules s x) (a : e.Pose x t) :
    IsoA (r.af ((o.reader s.U).obj x)) (e.reader.obj (cell p x t)) :=
  echoIso r.reindex (c := e.recut x t) hx.good (a.agrees (r.fresh hx))

theorem natural (hx : o.Rules s x) (hy : o.Rules s y) (a : e.Pose x t) (b : e.Pose y u)
    {f : MX M x.box y.box} (h : (o.lease s).pass false x y f) :
    r.af.map ((o.reader s.U).map x y f) ≫ₐ (r.iso hy b).hom =
      (r.iso hx a).hom ≫ₐ e.reader.map (cell p x t) (cell p y u) (fun j => f (p j)) :=
  echo_flash r.reindex (c := e.recut x t) (d := e.recut y u) hx.good hy.good
    (a.agrees (r.fresh hx)) (b.agrees (r.fresh hy)) (hx.port_sends hy h)

end Repeats
end Print
end Filmback

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
