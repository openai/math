module

public import OAI.NumberTheory.Langlands.Price.Scripts
public import OAI.NumberTheory.Langlands.DG.DGDMap

/-!
# Comparing two script presentations

Two universals for a common list of scripts. A price-displaying
functor, identity on raw inputs, is an enhanced equivalence:
the reverse extension exists by matching *both* prices, and uniqueness
follows by applying script-uniqueness on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Passage
open CategoryTheory Limits DG
open scoped ZeroObject

variable {R D T : DGCat.{0}}

private theorem round {j : Enh R D} {k : Enh R T} {S : Diag seq R → Prop}
    (u : seq.ScriptUP S j D)
    (a : seq.Admits S k) {F : Enh D T} {G : Enh T D}
    (e : F.comp j ≅ k) (f : G.comp k ≅ j)
    (r : seq.Realizes S j F) (s : seq.Realizes S k G) :
    DMap.mk F ≫ DMap.mk G = 𝟙 _ := by
  have t : seq.Realizes S j (G.comp F) := by
    refine r.post₂ G e (fun X h => ?_)
    obtain ⟨_,_,c⟩ := a X h
    exact ⟨_,_,c,s _ h _ _ c⟩
  have eta : seq.Realizes S j D.eta := by
    intro X h Y v c
    rw [DGCat.Obj.eta_post, DGCat.eta_h]
    exact c
  have i : (G.comp F).comp j ≅ D.eta.comp j := by
    rw [DGCat.Obj.comp_assoc, DGCat.Obj.eta_comp]
    exact (G.post _).h.mapIso e ≪≫ f
  obtain ⟨iso,_⟩ := u.lift_iso t eta i
  rw [← DMap.mk_comp, ← DMap.mk_eta]
  exact DMap.mk_eq.mpr ⟨iso⟩

variable [Stable D] [Stable T] {j : Enh R D} {k : Enh R T}
variable {P : Price D.triCat} {Q : Price T.triCat} {F : Enh D T}

omit [Stable D] [Stable T] in
private theorem edge (e : F.comp j ≅ k) (X : Diag seq R) :
    Nonempty (F.comp (j.comp X) ≅ k.comp X) := by
  rw [← DGCat.Obj.comp_assoc]
  exact ⟨(X.pre _).h.mapIso e⟩

theorem pres (e : F.comp j ≅ k) (d : P.Display Q F.h)
    (q : Q.DirectComplete) : P.Pres j = Q.Pres k := by
  funext X; apply propext
  rw [Price.Pres, Price.Pres, ← d.strongSeq_comp]
  have i := (edge e X).some
  exact ⟨(Price.stable_strongSeq q).via_iso i,(Price.stable_strongSeq q).via_iso i.symm⟩

private theorem null (d : P.Display Q F.h)
    (p : P.DirectComplete) (q : Q.DirectComplete)
    (X : Diag seq D) (x : P.FiniteProfile X) (h : seq.IsNull (F.comp X)) :
    seq.IsNull X := by
  suffices c : seq.IsColim (0 : X ⟶ 0) by
    intro Y y f
    obtain ⟨g,rfl⟩ := (c.universal Y y).2 f
    exact zero_comp
  rw [← x.conv_iff p, ← d.profileConv_comp,
    (d.finiteProfile_comp.mpr x).conv_iff q]
  have z := (F.post seq).h.map_isZero (isZero_zero _)
  exact ⟨seq.stable_isConst.via_iso z.isoZero.symm seq.stable_isConst.zero, fun Y y =>
    ⟨fun _ _ _ => z.eq_of_src _ _, fun f => ⟨0,(h _ y _).trans (h _ y f).symm⟩⟩⟩

theorem through {S} (e : F.comp j ≅ k) (d : P.Display Q F.h)
    (p : P.DirectComplete) (q : Q.DirectComplete)
    (x : S ≤ P.Pres j)
    (u : seq.ScriptUP S j D) (v : seq.ScriptUP S k T)
    (w : seq.ScriptUP S k D) :
    IsIso (DMap.mk F) := by
  have a (X) (h : S X) := Price.StrongSeq.finite (x _ h)
  have b (X) (h : S X) : Q.FiniteProfile (k.comp X) :=
    Price.StrongSeq.finite (show Q.Pres k X from pres e d q ▸ x _ h)
  have n : seq.RespectsNull S k j :=
    fun X h m => null d p q _ (a _ h)
      (seq.stable_isNull.via_iso (edge e X).some.symm m)
  obtain ⟨G,s,⟨f⟩⟩ := w.extend j (p.admits a) n
  have r := d.mapBounded.realizes p q a
  exact ⟨_,round u (q.admits b) e f r s,round v (p.admits a) f e s r⟩

end Passage

end OAI.NumberTheory.Langlands.LatticeModifications
