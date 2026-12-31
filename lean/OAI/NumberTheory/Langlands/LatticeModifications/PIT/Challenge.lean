module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue

/-!
# Clearing challenge

A challenge with source a packet consisting of one word with unit auxiliary.
The challenge: reverse a factorization, lifting under a presented family of
maps. Used to prove CM assertions: a cycle from such a source to a complex
responsible for a specific Eff reading has to come from the incoming
differentials (after switching).

We specify here the challenge and its **preview**: a year cost test, after
shifting by a marked word bringing labels into the live range.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I}

structure Term (I D : Type) where
  text : I → Tokens
  tag : Entry I D

@[instance_reducible]
def Term.sheet (s : Term I D) (M : Machine I) : Sheet M.N D :=
  ⟨.text M s.text, s.tag⟩

structure Term.OK (s : Term I D) (st : Station I) (r : Roles I) : Prop
    extends WordTag st s.text s.tag where
  usage : Usage st.U st.K st.F r s.text

/-- Challenge: lift through a finite family of packets (`ports`, a layer
in a test complex). -/
structure Challenge (M : Machine I) (s : Term I D) where
  src : Fidx
  tgt : Fidx
  port : src → Sheet M.N D
  dest : tgt → Sheet M.N D
  via (j k) : MX M (port j).box (dest k).box
  aim (k) : MX M (s.sheet M).box (dest k).box

variable [AddCommGroup D]

def positiveGap (h : Heading D ι) (x y : Entry I D) :=
  h.cone.Pos (Lab.qr (h.lab y - h.lab x))

def Office.slice (o : Office M D) (p : Sheet M.N D) (k : Bool)
    (r : Receipts M p.box) (i) : Sb (o.obj p.box i) :=
  (o.duo.cut p.tag.yaw k).claim r i

namespace Challenge
variable {s : Term I D} (c : Challenge M s)

/-- Challenge occurs in positive gap. -/
structure Valid (e : Edict M D ι) : Prop where
  start : s.OK e.st e.roles
  port (j) : e.loom.OK (c.port j) ∧ positiveGap e.head s.tag (c.port j).tag
  dest (k) : e.loom.OK (c.dest k) ∧ positiveGap e.head s.tag (c.dest k).tag
  via (j k) : e.program.Go false (c.port j) (c.dest k) (c.via j k)
  aim (k) : e.program.Go false (s.sheet M) (c.dest k) (c.aim k)

/-- Evaluation plane at a sheet shift. Solution criterion:
aim on high is covered by via on high, plus low (up to a defect). -/
def solution (o : Office M D) (x : Sheet M.N D)
    (r : ∀ j, Receipts M (x*c.port j).box) (t : ∀ k, Receipts M (x*c.dest k).box)
    (i : I) : Sb (o.obj (x*s.sheet M).box i) :=
  let f := bipro.lift fun k => o.map ((c.aim k).wl x.box) i
  let g := bipro.matrix fun k j => o.map ((c.via j k).wl x.box) i
  f.pull (g.push (Sb.prodPi fun j => o.slice (x*c.port j) false (r j) i) ⊔
    Sb.prodPi fun k => o.slice (x*c.dest k) true (t k) i)

def Preview (st : Station I) (o : Office M D) (x : Sheet M.N D) (m : I → Marker) :=
  ∀ u r t, Receipts.Valid st.U u →
    (∀ j, Receipts.Valid st.U (r j)) →
    (∀ k, Receipts.Valid st.U (t k)) →
      Ble st o.lamp m (o.slice (x*s.sheet M) false u) (c.solution o x r t)

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
