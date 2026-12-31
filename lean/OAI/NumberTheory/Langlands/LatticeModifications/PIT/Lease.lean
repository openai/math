module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure

/-!
# A lease

Raw cut-preservation for arrows. This suffices for reading such an
arrow, on eligible swarms at live yaws. All leases are defined by
year cost limits; includes zero leases. Similarly the raw gap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} (s : Station I)

/-- Surface, evaluable at earnings; no hypotheses about actual width metadata. -/
structure Valuable (h : Heading D ι) (p : Sheet M.N D) : Prop where
  swarm : Swarm s p.tag.width p.box
  live : h.Live p.tag

namespace Office
variable (o : Office M D)

/-- Cut at a vertex. -/
abbrev rate (p : Sheet M.N D) (k : Bool) :=
  o.duo.cut p.tag.yaw k

/-- Raw lease for unmasked tapes. -/
def lets (z : Bool) (p q : Sheet M.N D) (f : Tape M p.box q.box) :=
  ∀ k, f.Sends s (o.rate p k) (o.rate q (k||z))

@[instance_reducible]
def lease : Passage M D where
  pass z p q f := o.lets s z p q (f.tape o.mask)

/-- Default local slips. -/
def file (M : Machine I) (i : I) (A : Tokens) : Slip M i :=
  -- Choose a slip when existent. No support requirements.
  letI : Nonempty (Slip M i) := ⟨⟨∅,∅,0⟩⟩
  Classical.epsilon (fun r => r.Valid A)

def forms (M : Machine I) (a : Batch M.N) : Receipts M a :=
  fun i j => file M i (word ((a i).term j))

/-- Default quoted cuts. -/
abbrev room (p : Sheet M.N D) (k : Bool) :=
  (o.rate p k).claim (forms _ p.box)

/-- Depth image pushes. -/
def reach (p : Sheet M.N D) (i : I) :=
  ((o.lamp i).τ.app _).push (o.room p false i)

/-- Bill at stated receipts. -/
def price (p : Sheet M.N D) (i : I) :=
  (o.lamp i).ν ((o.room p false i).defect (o.room p true i))

def gapFee {n : ℕ} (X : Board M D n) (k : ℕ) :=
  Thin s o.lamp fun i =>
    gap _ (fun _ _ e => o.map (X.map e.le) i)
      (fun v => o.room (X.obj v) false i) (fun v => o.room (X.obj v) true i) k

/-- Raw location laws at a sheet. -/
structure Rules (p : Sheet M.N D) : Prop where
  auth : Receipts.Valid s.U (forms _ p.box)
  mono : Subtle s o.lamp (o.room p true) (o.room p false)
  self : o.lease s |>.pass false p p (MX.id _ _)
  deep : Subtle s o.lamp (o.reach p) (o.room p true)
  bounded : ∃ c, ∀ᶠ i in s.U.f, o.price p i ≤ c

variable [AddCommGroup D]

structure Checks (e : Edict M D ι) : Prop where
  primitive {n : ℕ} (X : Board M D n) (x : Context M D) :
    e.program.Runs X → e.program.cube X →
    x.OK e.st → (∀ v, x.Use e.st (X.obj v).box.use) →
    (X.wl x.sheet).Live e.head → ∀ k, o.gapFee e.st (X.wl x.sheet) k
  launch (l : Launch M D) (x : Context M D) :
    (∃ a b, l.OK e a b) →
    x.OK e.st → x.Use e.st l.all →
    (l.board.wl x.sheet).Live e.head → ∀ k, o.gapFee e.st (l.board.wl x.sheet) k

/-- Late assay on a band, away leases and gap. -/
def Late (e : Edict M D ι) (d : D) (z : ι → ℚ) (l : Launch M D) :=
  ∀ x : Context M D, x.OK e.st → x.Use e.st l.all →
    e.head.lab x.pre.tag = z →
    let B := (l.band d).wl x.sheet
    (∀ v, Band.Away v → e.head.Live (B.obj v).tag) →
      (∀ v w (h : Edge v w), Band.Away v → Band.Away w →
        (o.lease e.st).pass false (B.obj v) (B.obj w) (B.map h.le)) ∧
      ∀ k, 3 ≤ k → o.gapFee e.st B k

/-- The raw laws for verification. -/
structure Laws (e : Edict M D ι) : Prop extends o.Checks e where
  full : ∀ i, (o.lamp i).Full
  rules {p} : Valuable e.st e.head p → o.Rules e.st p
  valid : (o.lease e.st).Valid e

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
