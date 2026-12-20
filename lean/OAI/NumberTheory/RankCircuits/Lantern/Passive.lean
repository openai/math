module
-- OAI.NumberTheory.EllipticRank changes: Exact shelving via binned packet recodings.
public import OAI.NumberTheory.RankCircuits.Lantern.Node
public import OAI.NumberTheory.RankCircuits.Lantern.Weld
public import OAI.NumberTheory.RankCircuits.Lantern.Rays
public import OAI.NumberTheory.RankCircuits.Lantern.Silent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous
open NSA Leaf
open scoped Rack

namespace Rack

variable {E : EC.Env} {r : Rack} {j : EC.Job E} {B : Type}

def Stows (a : r.Row) (X : r.Packet j → B) : Prop :=
  ∀ ρ : r.Registry j, (∀ i : r.Axis, i.1 ≠ a → ρ i = 0) →
    ∀ p q, X (advance ρ p) = X (advance ρ q) ↔ X p = X q

end Rack

variable {E : EC.Env} {B : Obj.{0}}

/-- Reading's partition is preserved by these shifts. -/
@[internal] def Stows (r : Row) (X : Packet E ⟶ᵢ B) : Prop :=
  ★(Rack.Stows r X)

theorem Stows.shift {r} {X : Packet E ⟶ᵢ B} (h : Stows r X)
    {s : Stroke E} (o : OnRow r s) (a : Actor E) :
    Sends (advance (s (ifst a))) X X := by
  standardize with h o
  exact h _ (o a.1)

end Igneous

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

variable (z : Archive) [z.Ukulele] [z.Printer]
variable {B C : Obj.{0}}
open Hearth

open Harp Leaf

theorem cost_parallel {p : Permit} {d} (h : p.Allows d) {f : HPerm (Actor z.E)}
    (m : ∀ r, r ∈ p.rows → Parallel r f) (Y : z.Z.Pt) :
    z.harp.cost d (z.permActor f Y) = z.harp.cost d Y :=
  z.range_silent _ ((Tag.score_uses z.E d 0).mono (by
    rintro i ⟨r,h',k⟩; exact z.sound_comm_parallel k (m r (h.rows h')))) _

variable {z}
variable {p : Permit} {Y : z.Z.Pt}

theorem Node.d_parallel (h : z.Node p Y) {f : HPerm (Actor z.E)}
    (m : ∀ r, r ∈ p.rows → Parallel r f) :
    Y.d (z.permActor f Y) ≤ z.seed.d (z.permActor f z.seed) :=
  h.d_aut _ fun _ a => z.cost_parallel a m

theorem Node.parallel (h : z.Node p Y) {f : HPerm (Actor z.E)}
    (m : ∀ r, r ∈ p.rows → Parallel r f)
    (e : z.permActor f z.seed = z.seed) :
    z.permActor f Y = Y :=
  h.aut _ (fun _ a => z.cost_parallel a m) e

/-- Fixed by all row-local note actions. -/
def Shelves (z : Archive) [z.Ukulele] (r : Row) (Z : z.Z.Pt) : Prop :=
  ∀ i : Note z.E, SingleRow r i → z.sound (noteLine i) Z = Z

variable {r : Row} {Z : z.Z.Pt}

theorem Shelves.smul (h : z.Shelves r Z) (a : topS.R) : z.Shelves r (a • Z) := by
  intro i m
  rw [(z.sound (noteLine i)).embeds.smul, h i m]

theorem cost_shelved (k : ∀ r, r ∈ p.rows → z.Shelves r Z)
    {d} (h : p.Allows d) : z.harp.cost d Z = 0 :=
  z.range_zero _ ((Tag.score_uses z.E d 0).mono (by
    rintro i ⟨r,h',m⟩; exact k r (h.rows h') i m))

theorem Node.pair_shelved (h : z.Node p Y) (k : ∀ r, r ∈ p.rows → z.Shelves r Z) :
    z.seed.pair Z ≤ Y.pair Z :=
  h.pair fun _ a t => cost_shelved (fun r m => (k r m).smul t) a

variable [z.Weld] (z)

theorem shelves_enact {x : z.Cast}
    (e : ∀ s : Stroke z.E, OnRow r s → ∀ a, x (actorShift s a) = x a) :
    z.Shelves r (z.enact x) := by
  intro i m
  refine z.driveActor_enact (Vivid.note i).audition ?_
  intro a b h
  obtain ⟨s,k,rfl⟩ := m.shift h
  exact e s k b

theorem shelves_ray {X : Packet z.E ⟶ᵢ B} (k : Stows r X) :
    z.Shelves r (z.ray X) :=
  z.shelves_enact (x:=z.rayCast X) (fun s o a => by
    rw [rayCast_apply,rayCast_apply,seen_actorShift]
    exact z.penRay_eq (binned_advance _) (k.shift o a) _)

theorem shelves_back {X : Packet z.E ⟶ᵢ B} (k : Stows r X) :
    z.Shelves r (z.back X) :=
  z.shelves_enact (x:=z.backCast X) (fun s o a => by
    rw [backCast_apply,backCast_apply,seen_actorShift]
    exact z.penBack_eq (binned_advance _) (k.shift o a) _)

omit [z.Weld] in
theorem mtCast_shift (s : Stroke z.E) (a : Actor z.E) :
    z.mtCast (actorShift s a) = z.mtCast a := by
  have e : ifst (actorShift s a) = ifst a := by standardize; rfl
  rw [mtCast_apply,mtCast_apply,seen_actorShift,e]
  exact z.penMT_eq (binned_advance _) _ _

theorem shelves_mt (r) : z.Shelves r z.mt :=
  z.shelves_enact (x:=z.mtCast) fun s _ => z.mtCast_shift s

variable {z} {X : Packet z.E ⟶ᵢ B}

theorem Node.pair_ray (h : z.Node p Y) (k : ∀ r, r ∈ p.rows → Stows r X) :
    z.seed.pair (z.ray X) ≤ Y.pair (z.ray X) :=
  h.pair_shelved fun r m => z.shelves_ray (k r m)

theorem Node.pair_back (h : z.Node p Y) (k : ∀ r, r ∈ p.rows → Stows r X) :
    z.seed.pair (z.back X) ≤ Y.pair (z.back X) :=
  h.pair_shelved fun r m => z.shelves_back (k r m)

theorem Node.distance_mt [z.PrinterOK] (h : z.Node p Y) :
    (Y.d z.mt).val ≺ Q 451 := by
  have k : Y.d z.mt ≤ z.seed.d z.mt :=
    h.d_to fun _ a => cost_shelved (fun r _ => z.shelves_mt r) a
  rtrop [z.seed_distance]

end Archive
end OAI.NumberTheory.RankCircuits
