module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
public import OAI.NumberTheory.Langlands.Cube.Raise
import OAI.NumberTheory.Langlands.DG.EffTri
import OAI.NumberTheory.Langlands.DG.ChangeCells
import OAI.NumberTheory.Langlands.DG.Full
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.StableImage
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
# Raising steps

For resolving complexes into a packet domain, and for transporting
a counterexample to acyclicity under readings.
-/

namespace Test

open cpx

variable {ι : Type} (S : Test ι)

/-- Reach a packet domain by a denominator. -/
def Reach (X : S.Tw.Obj) (p : S.Packet → Prop) :=
  ∃ (Y : S.Tw.Obj) (_ : Cover Y p) (f : X ⟶ Y), IsIso (S.q.h.map f)

theorem resolvesOn_iff (p) : S.ResolvesOn p ↔ ∀ X, S.Reach X p :=
  Iff.rfl

variable {S}

namespace Reach

variable {X Y : S.Tw.Obj} {p p' : S.Packet → Prop}

theorem refl (h : Cover X p) : S.Reach X p :=
  ⟨X,h,𝟙 _,by rw [S.q.h.map_id]; infer_instance⟩

theorem pre (h : S.Reach Y p) (f : X ⟶ Y) (hf : IsIso (S.q.h.map f)) : S.Reach X p := by
  obtain ⟨Z,z,g,_⟩ := h
  exact ⟨Z,z,f ≫ g,by rw [Functor.map_comp]; infer_instance⟩

theorem trans (h : S.Reach X p) (k : ∀ Z, Cover Z p → S.Reach Z p') :
    S.Reach X p' := by
  obtain ⟨Z,z,f,hf⟩ := h
  exact (k Z z).pre f hf

end Reach


variable {n : ℕ} {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

theorem Reach.pre_map [MoritaLaw] {X : (cpx C).Obj} {p : S.Packet → Prop}
    {F G : C ⥤ S.Packet} [F.Additive] [G.Additive]
    (h : S.Reach ((map G).obj X) p)
    (α : F ⟶ G) (u : ∀ i, IsIso (S.gen.map (α.app (X.cell i)))) :
    S.Reach ((map F).obj X) p :=
  let Y := (map G).obj X
  h.pre ((mapTrans α).h.app X)
    (isIso_along ((map F).obj X) Y.cell Y.d Y.d_zero Y.d_sq
      (fun i => α.app (X.cell i)) (fun i j => (α.naturality (X.d i j)).symm)
      S.q u)

theorem reach_of_cube [RoofLaw] (X : (cpx C).Obj) {p : S.Packet → Prop}
    (K : Cube.Vtx n ⥤ (C ⥤ S.Packet)) [∀ v, (K.obj v).Additive]
    (total : ∀ i, S.null (Cube.tot (K ⋙ (evaluation _ _).obj (X.cell i))))
    (other : ∀ v ≠ ⊥, ∀ i, p ((K.obj v).obj (X.cell i))) :
    S.Reach ((map (K.obj ⊥)).obj X) p := by
  let L := map (FullDom.inc p)
  have : L.h.Full := (qff_map_inc p).full
  have k (v) (h : v ≠ ⊥) : L.h.essImage ((map (K.obj v)).obj X) :=
    ⟨scope p ((map (K.obj v)).obj X) (other v h),⟨Iso.refl _⟩⟩

  obtain ⟨Y,Z,⟨f,g,t⟩,⟨T,⟨e⟩⟩,z⟩ :=
    Cube.raise X K S.thick_null.toStable L.exact.stable_essImage total k
  have r : S.Reach (L.h.obj T) p := .refl (cover_map_inc T)
  change L.h.obj T ≅ Y at e
  have b := r.pre e.inv (by infer_instance)
  exact b.pre f ((S.q.exact t).iso₁ (S.null_iff.mp z))


namespace Reading

variable {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]

/-- Reading restricts along F to G. -/
def Matches (R : S.Reading D) (F : C ⥤ S.Packet) (G : C ⥤ D) : Prop :=
  ∃ d : ∀ c, R.dom (F.obj c), Nonempty (FullDom.lift F d ⋙ R.eval ≅ G)

omit [Linear ℚ D] in
theorem matches_self (R : S.Reading D) : R.Matches (FullDom.inc R.dom) R.eval :=
  ⟨fun c => c.ok, ⟨Iso.refl _⟩⟩

variable {R : S.Reading D} {F : C ⥤ S.Packet} {G : C ⥤ D}
    [F.Additive] [G.Additive]

theorem Matches.iso (h : R.Matches F G) (X) :
    ∃ s, Nonempty (R.apply ((map F).obj X) s ≅ (map G).obj X) := by
  obtain ⟨d,⟨e⟩⟩ := h
  exact ⟨fun _ => d _,⟨(mapIso e).app X⟩⟩

theorem Matches.bad_iff (h : R.Matches F G) (X) :
    R.Bad ((map F).obj X) ↔ ¬Acyclic ((map G).obj X) := by
  obtain ⟨s,⟨e⟩⟩ := h.iso X
  exact ⟨fun ⟨_,z⟩ ac => z (fun k => (ac k).of_iso e.symm),
    fun z => ⟨s,fun ac => z (fun k => (ac k).of_iso e)⟩⟩


theorem Bad.raise [MoritaLaw] (X : (cpx C).Obj) (h : R.Bad ((map F).obj X))
    (K : Cube.Vtx n ⥤ (C ⥤ D)) [∀ v, (K.obj v).Additive]
    (total : ∀ i, Acyclic (Cube.tot (K ⋙ (evaluation _ _).obj (X.cell i))))
    (m : R.Matches F (K.obj ⊥)) :
    ∃ v ≠ ⊥, ∀ R' : S.Reading D, R'.Matches F (K.obj v) → R'.Bad ((map F).obj X) := by
  rw [m.bad_iff] at h
  by_contra z
  apply h
  refine Cube.of_others X K thick_acyclic.toStable total (fun v hv => ?_)
  by_contra t
  exact z ⟨v,hv,fun _ k => (k.bad_iff X).mpr t⟩

theorem Bad.raise_self [MoritaLaw] {X : S.Tw.Obj} (h : R.Bad X)
    (K : Cube.Vtx n ⥤ (FullDom R.dom ⥤ D)) [∀ v, (K.obj v).Additive]
    (total : ∀ a, Acyclic (Cube.tot (K ⋙ (evaluation _ _).obj a)))
    (i : R.eval ≅ K.obj ⊥) :
    ∃ v ≠ ⊥, ∀ R' : S.Reading D, (d : ∀ x, R.dom x → R'.dom x) →
      (FullDom.widen d ⋙ R'.eval ≅ K.obj v) → R'.Bad X := by
  obtain ⟨X,rfl⟩ := (cover_iff _ _).mp h.choose
  obtain ⟨v,hv,t⟩ := h.raise X K (fun _ => total _) ⟨fun a => a.ok,⟨i⟩⟩

  exact ⟨v,hv,fun R' d e => t R' ⟨fun a => d _ a.ok, ⟨e⟩⟩⟩

end Reading
end Test
end OAI.NumberTheory.Langlands.LatticeModifications
