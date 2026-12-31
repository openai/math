module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Transfer
public import OAI.NumberTheory.Langlands.DG.ScriptsSplit
import OAI.NumberTheory.Langlands.Show

/-!
# Recovering the specification from script presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG

variable {B : SealBase} {s t : Seal B} {m : Mode}

/-- The comparison map from a solution to a candidate. -/
lemma Spec.comparison (hs : s.Spec m) (ht : t.Starts m)
    (complete : ∀ i, m.Complete (B.price i)) (inh : Nonempty B.I) :
    ∃ α : Enh s.S t.S, Nonempty (α.comp s.gen ≅ t.gen) ∧
      Nonempty (t.test.comp α ≅ s.test) ∧ ∀ i, (s.price i).Display (t.price i) α.h := by
  have d i : (DMap.mk s.test).Shows (s.price i) (B.price i) 1 :=
    DMap.shows_one.mpr ((hs.display i).of_iso (DMap.hMk _).symm)
  have e i : (DMap.mk t.test).Shows (t.price i) (B.price i) 1 :=
    DMap.shows_one.mpr ((ht.display i).of_iso (DMap.hMk _).symm)
  obtain ⟨α,⟨r⟩,g⟩ := hs.lift (ready_of_shows inh ht.complete complete e d)
    (k := t.gen) ⟨(t.gen.pre _).h.mapIso (DMap.mkRepIso _) ≪≫
      ht.agreement.some ≪≫ hs.agreement.some.symm ≪≫
      (s.gen.pre _).h.mapIso (DMap.mkRepIso _).symm⟩
  let v : t.test.comp α ≅ s.test :=
    (α.pre _).h.mapIso (DMap.mkRepIso _).symm ≪≫ r ≪≫ DMap.mkRepIso _
  refine ⟨α,g,⟨v⟩, fun i => Price.Display.of_iso ?_ (DMap.hMk _)⟩
  apply DMap.shows_one.mp (DMap.shows_of_trans (e i) ?_)
  rw [mul_one, ← DMap.mk_comp, DMap.mk_eq.mpr ⟨v⟩]
  exact d i

/--
Recover `Spec` from a script presentation on a category of raw cells.

Here the last hypothesis asks that in any sealing, the generator
diagram comes from a realization of the same raw cells (`k`, lifting `j`).
-/
theorem Starts.rebase [SealLaw] [RoofLaw]
    (ht : t.Starts m) (complete : ∀ i, m.Complete (B.price i)) (allow : m.up)
    (i : B.I) {R : DGCat.{0}} [Stable R] {j : Enh R t.S}
    {S : Diag seq R → Prop} (pres : seq.Presents S j)
    (fin : ∀ X, S X → (t.price i).FiniteProfile (j.comp X))
    (lift : ∀ (s : Seal B), s.Spec m → ∀ α : Enh s.S t.S,
      (α.comp s.gen ≅ t.gen) → (∀ v, (s.price v).Display (t.price v) α.h) →
      ∃ (k : Enh R s.S) (gen : Diag B.K R),
        Nonempty (α.comp k ≅ j) ∧ Nonempty (k.comp gen ≅ s.gen)) :
    t.Spec m := by
  obtain ⟨s,hs⟩ := SealLaw.exists_spec B m complete
  obtain ⟨α,⟨e⟩,-,d⟩ := hs.comparison ht complete ⟨i⟩
  obtain ⟨k,g,⟨a⟩,⟨b⟩⟩ := lift s hs α e d
  obtain ⟨β,⟨l⟩,⟨r⟩⟩ := pres.display_split fin (d i)
    ((hs.complete i).direct allow) ((ht.complete i).direct allow) a
  let v : j.comp g ≅ t.gen :=
    (g.pre _).h.mapIso a.symm ≪≫ eqToIso (DGCat.Obj.comp_assoc ..) ≪≫
      (α.post _).h.mapIso b ≪≫ e
  exact hs.transfer d ht r ((β.post _).h.mapIso v.symm ≪≫
    eqToIso (DGCat.Obj.comp_assoc ..).symm ≪≫ (g.pre _).h.mapIso l ≪≫ b)

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
