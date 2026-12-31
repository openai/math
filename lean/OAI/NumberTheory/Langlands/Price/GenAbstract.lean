module

public import OAI.NumberTheory.Langlands.Price.PresDense
public import OAI.NumberTheory.Langlands.Price.PullDisplay
public import OAI.NumberTheory.Langlands.DG.Quot

/-!
# Abstract generation via lifts of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

open seq Limits

section

variable {C B L : TriCat.{0}}

/--
For every threshold and object representing a presentation, one can realize
the cut after some outgoing denominator.
-/
def LiftsCuts (P : Price B) (a : C ⥤ B) : Prop :=
  ∀ r x, ∃ y z w, (∃ f : x ⟶ y, IsIso (a.map f)) ∧ C.ext z y w ∧
    P.High r (a.obj z) ∧ P.Low r (a.obj w)

lemma LiftsCuts.restricts {F : C ⥤ L} {G : L ⥤ B} {P : Price B}
    [G.ReflectsIsomorphisms] (h : P.LiftsCuts (F ⋙ G)) (s : F.EssSurj)
    (f : TriCat.Exact F) (g : TriCat.Exact G) : P.Restricts G := by
  apply restricts_of_cut g
  intro r X
  obtain ⟨x,⟨a⟩⟩ := s.mem_essImage X
  obtain ⟨y,_,_,⟨u,e⟩,t,m,n⟩ := h r x
  change IsIso (G.map (F.map u)) at e
  have := isIso_of_reflects_iso (F.map u) G
  exact ⟨_,_,m,n,(t.map f).of_iso (.refl _) ((asIso (F.map u)).symm ≪≫ a) (.refl _)⟩

lemma roofs_section {C L B : Type*} [Category* C] [Category* L] [Category* B]
    (F : C ⥤ L) (r : HasRoofs F) (s : F.EssSurj)
    (G : L ⥤ B) (H : B ⥤ L) (t : H.EssSurj) (e : H ⋙ G ≅ 𝟭 _) :
    HasRoofs (F ⋙ G) ∧ (F ⋙ G).EssSurj := by
  have : G.EssSurj := ⟨fun x => ⟨_,⟨e.app x⟩⟩⟩
  have : (H ⋙ G).Full := Functor.Full.of_iso e.symm
  have : G.Full := by
    refine G.full_of_comp_essSurj H ?_
    intro x y f
    obtain ⟨g,h⟩ := (H ⋙ G).map_surjective (X := x) (Y := y) f
    exact ⟨_,h⟩
  refine ⟨?_,inferInstance⟩
  intro x y f
  obtain ⟨g,h⟩ := G.map_surjective (X := F.obj x) (Y := F.obj y) f
  obtain ⟨z,i,j,b,a⟩ := r g
  refine ⟨z,i,j,G.map_isIso _,?_⟩
  rw [← h]
  exact (G.map_comp _ _).symm.trans (congrArg (G.map ·) a)

end

variable {R D A L : DGCat.{0}}

lemma conservative_of_kernel [Stable D] [Stable L] (F : Enh A L) (s : F.h.EssSurj)
    (G : Enh L D) (k : ∀ x, IsZero (G.h.obj (F.h.obj x)) → IsZero (F.h.obj x)) :
    G.h.ReflectsIsomorphisms :=
  ⟨fun f => G.exact.reflect_isIso_of_isZero (fun y z => by
    obtain ⟨x,⟨e⟩⟩ := s.mem_essImage y
    exact (k x (z.of_iso (G.h.mapIso e))).of_iso e.symm) f inferInstance⟩

lemma factor_kernel [RoofLaw] [Stable A] [Stable D] (j : Enh A D) :
    ∃ (L : DGCat.{0}) (_ : Stable L) (F : Enh A L) (G : Enh L D), G.comp F = j ∧
      G.h.ReflectsIsomorphisms ∧ F.h.EssSurj ∧ HasRoofs F.h := by
  let n := fun x => IsZero (j.h.obj x)
  have v := A.quotient_verdier n (D.triCat.thick_zero.comap j.exact)
  obtain ⟨G,e⟩ := A.quotient_desc n j (fun _ h => h)
  refine ⟨_,inferInstance,_,G,e,conservative_of_kernel _ v.essSurj _ ?_,v.essSurj,
    fun _ _ f => v.roof f⟩
  have k := congrArg DGCat.Obj.h e
  rw [DGCat.Obj.comp_h] at k
  intro x z
  apply (v.isZero_iff (X := x)).mpr
  change IsZero (j.h.obj x)
  rw [← k]
  exact z


variable [Stable D] {I : Type*}

/--
Sealing property needed of D: to get a price-preserving section of a display
from a complete space, it suffices to lift the map on raw objects.
-/
def Sealed (P : I → Price D.triCat) (j : Enh R D) : Prop :=
  ∀ (L : DGCat.{0}) [Stable L] (Q : I → Price L.triCat) (G : Enh L D),
    (∀ i, (Q i).DirectComplete) → (∀ i, (Q i).Display (P i) G.h) →
    ∀ k : Enh R L, Nonempty (G.comp k ≅ j) →
      ∃ H : Enh D L, Nonempty (G.comp H ≅ D.eta) ∧ Nonempty (k ≅ H.comp j) ∧
        ∀ i, (P i).Display (Q i) H.h

variable [Stable R] {j : Enh R D} {P : I → Price D.triCat} {S : Diag seq R → Prop}

/-- Generation criterion. The script class S selects sequences
strong on display (price-independent). Let D be complete and sealed with these
prices. Assume lifts of cut triangles of displayed colimits after outgoing
denominators. Then taking displayed colimits is a localization.

The hypothesis cut is phrased for any script cone and stable instance
(the latter available by stability of S).
-/
theorem Sealed.presents [RoofLaw] [Nonempty I]
    (z : Sealed P j) (dc : ∀ i, (P i).DirectComplete) (e : ∀ i, S = (P i).Pres j)
    (cut : ∀ [Stable (Scripts S)] (c : ScriptCone S j) (i),
      (P i).LiftsCuts (C := (Scripts S).triCat) c.apex.h) :
    Presents S j := by
  obtain ⟨t⟩ := ‹Nonempty I›
  have p : S ≤ (P t).Pres j := le_of_eq (e t)
  have s : (seq ⤇ R).triCat.Stable S := by rw [e t]; exact stable_pres (dc t)
  have a : Admits S j := by rw [e t]; exact admits_pres (dc t)
  have b : ∀ n X, Stops n X → S X := by rw [e t]; exact pres_stops
  obtain ⟨c⟩ := a.cone
  have : Stable (Scripts S) := (seq ⤇ R).stable_full s
  refine ⟨s,b,c,?_⟩
  obtain ⟨L,_,F,G,sq,_,sur,r⟩ := factor_kernel c.apex
  have h : F.h ⋙ G.h = c.apex.h := by rw [← DGCat.Obj.comp_h,sq]
  have u (i) : (P i).Restricts (C := L.triCat) G.h := LiftsCuts.restricts (by rw [h]; exact cut c i)
    sur F.exact G.exact
  let Q i := (P i).restrict (C := L.triCat) G.h (u i)
  have d (i) : (Q i).Display (P i) G.h := (u i).display
  have qc (i) : (Q i).DirectComplete :=
    complete_pres c (e i) sq (r.cospans F.exact) sur (d i) (dc i)
  obtain ⟨v⟩ := enter_exists b
  obtain ⟨H,⟨g⟩,⟨k⟩,f⟩ := z L Q G qc d (F.comp v.raw) (by
    rw [← DGCat.Obj.comp_assoc,sq]
    exact c.enter v)
  have t' := dense_pres (dc t) (qc t) c b p sq (d t) v k (f t) sur
  rw [← h]
  exact roofs_section F.h r sur G.h H.h t'
    ((eqToIso (DGCat.Obj.comp_h G H).symm) ≪≫ underlyingIso g ≪≫ eqToIso D.eta_h)

end OAI.NumberTheory.Langlands.Price
