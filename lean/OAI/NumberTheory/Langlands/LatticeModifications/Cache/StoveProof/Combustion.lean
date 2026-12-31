module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof.Ray
import OAI.NumberTheory.Langlands.Probe.Network
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof.Operations
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof.Criterion
import Mathlib.Analysis.Convex.PathConnected
import OAI.NumberTheory.Langlands.Price.Continuation
import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.PacketBound

/-!
# From smoke to pipe

The boost argument. Test bounded extension on a high ray of packets to
obtain bounded extension into the whole tester rep venue.

* Choose a pencil pointing along that ray. Along this pencil a stable
  property of the resulting enhanced evaluations propagates from high
  widths to every vertex (one Koszul argument). Bounded extension
  is such a property by the fullness afforded by script presentation.
* Hence extend into probes of that pencil with vertexwise boundedness;
  recovery estimates give boundedness for the probe price.
* This solves the problem in the venue because of display along that pencil.

A variant works if we merely want bounded extension on all vertices
and have a display into a complete price.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof

open _root_.CategoryTheory DG

variable {R X Y : DGCat.{0}} [Stable X] [Stable Y]
variable {P : Price X.triCat} {j : Enh R X} {Q : Price Y.triCat}
open Probe

variable [RoofLaw] [Stable R] (h : Hearth P j)
include h

variable [PricingAPI] [FundingAPI]

private theorem probe_pipe (qc : Q.Complete)
    {ι : Type} [Fintype ι] {g : ι → ℕ} {w : ι → ℂ} (hw : w ∈ upper)
    (F : Enh R (Probe.cat ℚ g Y))
    (p : ∀ i, Pipe P j Q ((vert Y i).enh.comp F)) :
    Pipe P j (Probe.price g ⟨Q,qc⟩ w) F := by
  obtain ⟨G,b,e⟩ := vertex_lift h qc.directComplete F p
  refine ⟨G, (funded g ⟨Q,qc⟩ hw).bounded_near 0 (Filter.Eventually.of_forall fun x => ?_), e⟩
  have a := b (corner g x)
  rw [DGCat.Obj.comp_h, Strict.enh_h] at a
  exact a

variable [Test.PianoLaw] [Test.TariffLaw]
variable {ι : Type} {S : Test ι} {d : ℕ} {F : Enh R (S.Rep Y)}

private theorem whole (qc : Q.Complete) (r : S.Rich d) (smoke : Smokes P j S Q F)
    {ok z} (hz : z ∈ S.cone.tube) :
    Pipe P j ((S.venue Q ok).P.price z) F := by
  obtain ⟨v,hv,p⟩ := smoke
  obtain ⟨g,_,⟨a⟩⟩ := r.pencil (beam v) (fun _ => hv)
  have hw : (fun _ : Unit => Complex.I) ∈ upper := fun _ => by simp
  have hz' := beam_route hv hw
  have cost := r.priced qc
  obtain ⟨_,c⟩ := Price.exists_close S.cone.convex_tube.isPreconnected cost.bench.cont hz' hz
  refine pipe_shift ?_ c.mapBounded
  refine pipe_reflect h (cost.complete hz').directComplete (L := (a.arm.pre Y).enh)
    (T := Probe.price g ⟨Q,qc⟩ (fun _ => Complex.I)) ?_ (Probe.complete _ _ _).directComplete ?_
  · rw [Strict.enh_h]
    exact a.display r ⟨Q,qc⟩ (h := ok) hw hz'
  · exact probe_pipe h qc hw _ (beam_all r a (pipe_stable h qc.directComplete) F p)

variable [Test.OperatorLaw]

private theorem whole_vertex (qc : Q.Complete) (r : S.Rich d) (smoke : Smokes P j S Q F)
    (i : S.T.Obj) : Pipe P j Q ((vert Y (K := S.T.bar) i).enh.comp F) := by
  obtain ⟨z,hz⟩ : S.cone.tube.Nonempty := by
    obtain ⟨_,v,_⟩ := smoke
    have upperI : (fun _ : Unit => Complex.I) ∈ upper := fun _ => by simp
    exact ⟨_,beam_route v upperI⟩
  refine pipe_comp (whole h qc r smoke (ok := (r.priced qc).feasible) hz) ?_
  rw [Strict.enh_h]
  exact r.vertex_bounded Q qc hz i

private theorem boost {Z : DGCat.{0}} [Stable Z] (T : Price Z.triCat) (L : Enh Y Z)
    (qc : Q.DirectComplete) (l : Q.Display T L.h) (tc : T.Complete)
    (r : S.Rich d) (smoke : Smokes P j S Q F) (i : S.T.bar.Obj) :
    Pipe P j Q ((vert Y i).enh.comp F) := by
  have eq (k : S.T.bar.Obj) :
      (vert Z k).enh.comp ((L.post S.T.bar).comp F) = L.comp ((vert Y k).enh.comp F) := by
    rw [← DGCat.Obj.comp_assoc, Strict.enh_comp (vert Z k), L.vert_post, DGCat.Obj.comp_assoc]
  apply pipe_reflect h qc l tc.directComplete
  rw [← eq]
  apply whole_vertex h tc r
  obtain ⟨v,hv,p⟩ := smoke
  refine ⟨v,hv,p.mono ?_⟩
  rintro t ⟨x,a,b,u⟩
  refine ⟨x,a,b,?_⟩
  rw [Test.atPacket, eq]
  exact pipe_comp u l.mapBounded

public theorem stove : Stove P j where
  works qc := ⟨fun _ => criterion h qc, vertex_lift h qc,
    fun _ _ _ => pipe_reflect h qc⟩
  whole qc r s hz := whole h qc r s hz
  boost T L _ _ _ _ qc l tc r s := boost h T L qc l tc r s

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof
