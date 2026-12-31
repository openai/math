module

public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pipe
import OAI.NumberTheory.Langlands.StoveProofHeat
import OAI.NumberTheory.Langlands.DG.StoveProofVertex
import OAI.NumberTheory.Langlands.DG.ScriptsSplit
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Operations on pipes (bounded extension)

Compose a pipe with a bounded functor. For presented sources, bounded
extension is very flexible. It is stable because fullness applies on
such extensions. Vertex extension problems combine because bounded lifts
realize scripts. We can solve the extension problem on a displayed postcompose
instead, when both prices are complete.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof

open CategoryTheory DG

variable {R X Y : DGCat.{0}} [Stable X] [Stable Y]
variable {P : Price X.triCat} {j : Enh R X} {Q : Price Y.triCat}
variable {Z : DGCat.{0}} [Stable Z] {T : Price Z.triCat}

variable {L : Enh Y Z} {F : Enh R Y}

lemma pipe_comp (p : Pipe P j Q F) (l : Q.MapBounded T L.h) :
    Pipe P j T (L.comp F) := by
  obtain ⟨G,g,⟨e⟩⟩ := p
  refine ⟨L.comp G, ?_, ⟨seq.iso_under e L⟩⟩
  rw [DGCat.Obj.comp_h]
  exact g.trans l

lemma pipe_shift (p : Pipe P j Q F) {T : Price Y.triCat} (l : Q.MapBounded T (𝟭 _)) :
    Pipe P j T F :=
  let ⟨G,g,e⟩ := p
  ⟨G,(g.trans l).of_iso (G.h.rightUnitor),e⟩

variable [RoofLaw] [Stable R] (h : Hearth P j) (qc : Q.DirectComplete)
include h qc

theorem pipe_stable : (R ⇉ Y).triCat.Stable (Pipe P j Q) :=
  (P.stable_functor_bounded Q).imageOn (j.pre Y).exact fun a b =>
    ((h.pres.up Y).bijective _ _ (a.realizes_pres h.dc qc) (b.realizes_pres h.dc qc)).2

theorem pipe_reflect (l : Q.Display T L.h) (tc : T.DirectComplete)
    (p : Pipe P j T (L.comp F)) : Pipe P j Q F := by
  obtain ⟨M,m,⟨e⟩⟩ := p
  obtain ⟨G,u,v,-⟩ := (h.pres.up Y).display_lift (Price.admits_pres h.dc) (h.pres.up Z) l qc tc
    e.symm (m.realizes_pres h.dc tc)
    (fun _ x => (Price.StrongSeq.comp x h.dc m).finite)
  have b := m.of_iso (underlyingIso v.symm)
  rw [DGCat.Obj.comp_h] at b
  obtain ⟨⟨a,s⟩,k,mass⟩ := b
  exact ⟨G, ⟨⟨a, fun _ _ h => l.ge_iff.mp (s.ge h), fun _ _ h => l.low_iff.mp (s.low h)⟩,
    k, fun x => (l.mass _).ge.trans (mass x)⟩, ⟨u⟩⟩

theorem vertex_lift {K : Shape} (F : Enh R (K ⤇ Y))
    (p : ∀ i, Pipe P j Q ((vert Y i).enh.comp F)) :
    ∃ G : Enh X (K ⤇ Y),
      (∀ i, P.MapBounded Q ((vert Y i).enh.comp G).h) ∧ Nonempty (G.comp j ≅ F) := by
  choose M m e using p
  obtain ⟨G,u,v⟩ := (h.pres.up (K ⤇ Y)).of_vertex_lifts (Price.admits_pres h.dc)
    (h.pres.up Y) F M (fun i => (m i).realizes_pres h.dc qc) (fun i => (e i).some)
  exact ⟨G,fun i => (m i).of_iso (underlyingIso (v i).some.symm),u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof
