module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Totem
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Inspection

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


open Space Shape Filter

private lemma through_many {k : Type} [CommRing k] {I : Type} [Finite I]
    {X Y : I → Space k} (f : ∀ i, X i ⟶ Y i)
    (P : Prism k) (y : ∀ i, Y i P.R)
    (h : ∀ i, point (y i) P.star ∈ Set.range (ptMap (f i))) :
    ∃ (Q : Prism k) (φ : P.R ⟶ Q.R), ∀ i,
      ∃ x, (f i).app x = (Y i).map φ (y i) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ (Q : Prism k) (φ : P.R ⟶ Q.R), ∀ i ∈ s,
      ∃ x, (f i).app x = (Y i).map φ (y i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨P, 𝟙 _, by simp⟩
  | insert i s _ ih =>
    obtain ⟨Q,φ,r⟩ := ih
    obtain ⟨p,e⟩ := h i
    obtain ⟨R,w,rfl⟩ := Prism.of_point p
    rw [ptMap_point] at e
    obtain ⟨T,u,g,t⟩ := R.common Q _ ((Y i).map φ (y i))
      (e.trans (by rw [point_map, P.star_eq (primeMap φ Q.star)]))
    refine ⟨T,φ ≫ g,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨_, by rw [map_comp,← t,← Hom.naturality]⟩
    · obtain ⟨x,hx⟩ := r j hj
      exact ⟨(X j).map g x, by rw [Hom.naturality,hx,map_comp]⟩


private def fitsAll (S : Shape R) (a : ℕ) :=
  ∀ i, BasicBound R.p R.k R.σ (S.profile i).word a

private lemma fits_high (S : Shape R) [BasicMarkAPI R.p R.k R.n R.E] :
    ∀ᶠ a in atTop, fitsAll S a := by
  unfold fitsAll
  refine eventually_all.mpr fun i => ?_
  obtain ⟨n,h⟩ := BasicMarkAPI.bound (p := R.p) (k := R.k) R.σ (S.profile i).word
  exact (eventually_ge_atTop n).mono fun _ ge => h.mono ge

private lemma fits_badge {a} (ha : fitsAll S a)
    (P : Prism R.k) (y : S.atlas ⊤ P.R) (hy : ∀ i, i ∈ rainBasic P y) :
    ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (b : Badge S Q.R),
      b.data = (S.atlas ⊤).map φ y ∧ S.PoleBound b.pole a := by
  have hb (i) : point (S.fileSlot y i) P.star ∈ uAtlas.basic _ _ _ _ _ := by
    obtain ⟨Q,φ,u⟩ := hy i
    have v := S.basic_of_markable _ i u Q.star
    rw [fileSlot,Hom.naturality,point_map,P.star_eq (primeMap φ Q.star)] at v
    exact v
  obtain ⟨Q,φ,h⟩ := through_many
    (fun i => uBranch.pieceProject R.p R.k R.σ (S.profile i).word a ⊤ ⊤)
    P (S.fileSlot y) (fun i => ha i (hb i))
  let x := (S.atlas ⊤).map φ y
  have marks (i) : ∃ g, ∃ h : S.Mark x i g, (marked.piece _ _ _ _ a).mem h.land := by
    obtain ⟨d,e⟩ := h i
    rw [fileSlot, ← Hom.naturality] at e
    obtain ⟨g,m,t⟩ := S.exists_ticket x i d.1.1 e
    refine ⟨g,m,?_⟩
    rw [Mark.land,t,d.2]
    exact d.1.2.2
  choose g m u using marks
  exact ⟨Q,φ,⟨x,g,m⟩,rfl,u⟩


lemma totem_covers (S : Shape R) (B : Set R.I) [BasicMarkAPI R.p R.k R.n R.E] :
    ∀ᶠ a in atTop, ∀ (q : Eon) (h : q.Valid (S.arrow B) a)
      (P : Prism R.k) (x : S.atlas ⊤ P.R) (_ : B ⊆ rainBasic P x),
      ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (z : h.brooch.Z Q.R),
        (S.forget le_top).app ((S.atlas ⊤).map φ x) = h.brooch.f.app z := by
  refine (fits_high (S.arrow B)).mono fun a ha q h P x hx => ?_
  obtain ⟨Q,φ,b,e,p⟩ := fits_badge ha P ((S.aim B ⊤).app x)
    (fun i => hx i.2)
  obtain ⟨w,r⟩ := h.totem_point b p
  refine ⟨Q,φ,⟨(w,_),?_⟩,rfl⟩
  exact r.low.symm.trans (congrArg ((S.arrow B).forget le_top).app e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
