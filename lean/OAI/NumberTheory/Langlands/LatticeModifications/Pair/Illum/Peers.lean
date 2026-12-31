module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Noon

/-!
# Peer change of wires honors K

This binds `Noon` to `Peers.changeWire`.
The viewer AI there can be read on wires;
we verify that such readings in the two axes of the Deal
carry all kernels (in the sense of `Sounding`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law]
    {F G : Face} {c d : Seal.Mode}
    {x : StarFinder f U F m c} {y : StarFinder f U G m d}
    {a : (f.bare U F m c).Scope} {b : (f.bare U G m d).Scope}
    {e : Spool f U}
    {l : Mount e x.focus} {n : Mount e y.focus}
    {u : a.Open} {v : b.Open}
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {p : Deal (l.hall x.lens u) (n.hall y.lens v) Z} {k : Bank (f.A U)}
    {i i' : a.Eye} {j j' : b.Eye}

private lemma peer_change (s : x.Peers i i') :
    s.changeWire = (x.lens.album a).changeEyes (i := i) (j := i') s.test := by
  apply IsoA.ext
  change _ = _ ≫ₐ _ ≫ₐ _
  erw [← Mor.seq_assoc, s.seed, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

theorem peer_left (good : p.Good k) (s : x.Peers i i') (z : Z) :
    ReadsLeft e.toEcho.A s.changeWire (p.ker i j z) (p.ker i' j z) := by
  rw [peer_change s]
  exact (l.setup x.lens u).read_left good s.test j z

theorem peer_right (good : p.Good k) (t : y.Peers j j') (z : Z) :
    ReadsRight e.toEcho.A t.changeWire (p.ker i j z) (p.ker i j' z) := by
  rw [peer_change t]
  exact (n.setup y.lens v).read_right good t.test i z

theorem ReadThrough.peers
    (good : p.Good k) (s : x.Peers i i') (t : y.Peers j j') (z : Z) :
    ReadThrough e.toEcho s.changeWire t.changeWire (p.ker i j z) (p.ker i' j' z) :=
  ⟨_, peer_left good s z, peer_right good t z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
