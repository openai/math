module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pipe
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.DG.SeqUP
import OAI.NumberTheory.Langlands.DG.SeqExtend
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Criterion on colimits for bounded extension

Test phase and mass boundedness at script apices. This same test ensures
the input functor admits an extension, as it respects null scripts! Then
extension realizing script colimits exists by presentation. The test now
verifies boundedness for it, since the presentation sees every object.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof

open CategoryTheory DG

variable {R X Y : DGCat.{0}} [Stable X] [Stable Y]
variable {P : Price X.triCat} {j : Enh R X} {Q : Price Y.triCat}
variable {F : Enh R Y}

private lemma tip_iso {d k : ℝ} {x x' y y'} (t : Tip P Q d k x y) (i : x ≅ x') (j : y ≅ y') :
    Tip P Q d k x' y' where
  ge g q l := Q.high_iso (t.ge (fun _ l => P.high_iso (g l) i.symm) l) j
  low g := Q.low_iso (t.low (P.low_iso g i.symm)) j
  mass := by rw [← P.mass_iso i, ← Q.mass_iso j]; exact t.mass

omit [Stable X] [Stable Y] in
private lemma scriptIso (G : Enh X Y) (e : G.comp j ≅ F) (Z : Diag seq R) :
    Nonempty (G.comp (j.comp Z) ≅ F.comp Z) := by
  rw [← DGCat.Obj.comp_assoc]
  exact ⟨(Z.pre Y).h.mapIso e⟩

lemma flue_of_pipe (p : Pipe P j Q F) : Flue P j Q F := by
  obtain ⟨G,b,⟨e⟩⟩ := p
  obtain ⟨d,h⟩ := b.phase
  obtain ⟨k,m⟩ := b.mass
  refine ⟨d,k,fun Z x u s => ?_⟩
  obtain ⟨i⟩ := scriptIso G e Z
  exact ⟨_, i.inv ≫ (G.post seq).h.map u,
    (s.comp b).iso i (Iso.refl _) (by simp), ⟨fun g => h.ge g, fun g => h.low g, m _⟩⟩

lemma flue_null (pc : P.DirectComplete) (qc : Q.DirectComplete)
    (f : Flue P j Q F) :
    seq.Admits (P.Pres j) F ∧ seq.RespectsNull (P.Pres j) j F := by
  obtain ⟨_,_,h⟩ := f
  constructor
  · intro Z s
    obtain ⟨_,_,u⟩ := Price.StrongSeq.exists_src s pc
    obtain ⟨_,_,v,_⟩ := h _ _ _ u
    exact ⟨_,_,v.isColim qc⟩
  · intro Z s n
    obtain ⟨_,_,u⟩ := Price.StrongSeq.exists_src s pc
    obtain ⟨_,_,v,t⟩ := h _ _ _ u
    refine (v.isColim qc).zero_iff.mp (Q.mass_eq_zero_iff.mp
      ((t.mass.trans ?_).antisymm (Q.mass_nonneg _)))
    rw [P.mass_of_isZero ((u.isColim pc).zero_iff.mpr n), mul_zero]

variable [Stable R]

lemma bounded_realization (h : Hearth P j) (qc : Q.DirectComplete)
    (f : Flue P j Q F) (G : Enh X Y)
    (e : G.comp j ≅ F) (r : seq.Realizes (P.Pres j) j G) : P.MapBounded Q G.h := by
  obtain ⟨c,_,ess⟩ := h.pres.cone
  obtain ⟨d,k,t⟩ := f
  suffices all : ∀ x, Tip P Q d k x (G.h.obj x) from
    ⟨⟨d, fun _ _ => (all _).ge, fun _ _ => (all _).low⟩, k, fun x => (all x).mass⟩
  intro x
  obtain ⟨⟨Z,s⟩,⟨i⟩⟩ := ess.mem_essImage x
  have a := c.colim ⟨Z,s⟩
  obtain ⟨y,v,q,p⟩ := t Z _ _ ((Price.StrongSeq.src_iff s h.dc).mpr a)
  obtain ⟨w⟩ := scriptIso G e Z
  have q' : Q.SRC (w.hom ≫ v) := q.iso w.symm (Iso.refl _) (by simp)
  obtain ⟨j,_⟩ := (q'.isColim qc).uniq (r Z s _ _ a)
  exact tip_iso p i ((seq.vertZero Y).h.mapIso j ≪≫ G.h.mapIso i)

theorem criterion [RoofLaw] (h : Hearth P j) (qc : Q.DirectComplete) :
    Pipe P j Q F ↔ Flue P j Q F := by
  refine ⟨flue_of_pipe, fun f => ?_⟩
  obtain ⟨a,n⟩ := flue_null h.dc qc f
  obtain ⟨G,r,⟨e⟩⟩ := (h.pres.up Y).extend F a n
  exact ⟨G,bounded_realization h qc f G e r,⟨e⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof
