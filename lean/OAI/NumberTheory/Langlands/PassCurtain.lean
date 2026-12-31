module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Acting across an interior entry -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory DG

variable {N : Ac.{0}} [Tensor N]

lemma ActionA.DSlide.inv {C D : DGCat.{0}} [Stable C] [Stable D]
    {s : ActionA C.triCat.ac N} {t : ActionA D.triCat.ac N} {F : C ⟶ D} [IsIso F]
    (h : s.DSlide t F) : t.DSlide s (inv F) := by
  have c : s.DSlide s (F ≫ CategoryTheory.inv F) := (IsIso.hom_inv_id F).symm ▸ DSlide.id s
  refine ((over_seq (.basic F.rep) (.basic (CategoryTheory.inv F).rep)
    (DMap.mk_rep _) (DMap.mk_rep _)).mp c).unpre h.on_rep ?_
  constructor
  · intro y
    exact ⟨_,⟨acIso (F.hCounit.app y)⟩⟩
  · intro x y f
    let X : C.Obj := x
    let Y : C.Obj := y
    obtain ⟨g,e⟩ := F.h.map_surjective (X := X) (Y := Y) f
    refine ⟨_,aid x,g,?_,?_⟩
    · rw [AF.map_aid]
      exact (IsoA.refl _).hom_isIso
    · rw [AF.map_aid,Mor.aid_seq]
      exact e.symm

namespace LatticeModifications
open Lab
variable [Abel N] [Measured N]
    {ι κ μ : Type} {L : Lab ι} {M : Lab κ} {H : Lab μ}
    {V : L.Venue} {W : M.Venue} {X : H.Venue}
    {p : Performance W.C N}

namespace Lab.Venue

variable {e : Performance V.C N} {F : V.C ⟶ W.C} {G : W.C ⟶ X.C}
    {u : Performance X.C N}

lemma DrawCurtain.pull (h : V.DrawCurtain W e p F)
    {q} (k : q ∈ W.curtain p) : F.pull q ∈ V.curtain e := h q k

lemma DrawCurtain.collect (h : V.DrawCurtain W e p F)
    {q} (k : q ∈ W.curtain p) (r) : F.collect r q ∈ V.curtain e :=
  (V.curtain e).smul_of_tower_mem r⁻¹ (h.pull k)

variable [CurtainLaw N]

lemma DrawCurtain.refl (V : L.Venue) (e : Performance V.C N) :
    V.DrawCurtain V e e (𝟙 _) := by
  intro q k
  have h : q ∘ DMap.obj (𝟙 _) = q :=
    funext fun x => CurtainLaw.invariant k (DMap.objId V.C x)
  exact h.symm ▸ k

lemma DrawCurtain.trans (h : V.DrawCurtain W e p F) (g : W.DrawCurtain X p u G) :
    V.DrawCurtain X e u (F ≫ G) := by
  intro q k
  have a : q ∘ (F ≫ G).obj = (q ∘ G.obj) ∘ F.obj :=
    funext fun x => CurtainLaw.invariant k (F.objComp G x)
  exact a.symm ▸ h _ (g q k)

end Lab.Venue

namespace Scene.Carnival
variable [SealLaw] {A : Scene L} {m : Seal.Mode} {r : A.seed.Carriage N}
    {e : Performance (A.sec m).C N} {F : (A.sec m).C ⟶ W.C}
    {g : A.seed.Rep W.C.Obj} {r' : Route ι κ} {w : ℝ}
variable (h : A.Carnival m r e) (s : (A.sec m).Staffed) (t : W.Staffed) (b : W.Seated m)
    (k : W.Festive p) (d : r.Rides g.trace p.action) (a : W.P.Admits L r')
    (f : A.Points m W r' g w F)
include h s t b k d a f

lemma slide_entry : e.action.DSlide p.action F := by
  refine h.slide ?_ ?_ d (f.at_new s.bench t.bench a)
  · exact fun _ hz => b (a.spec hz).mem
  · intro x
    rcases k.access x with ⟨u,w⟩|z
    · exact Or.inl ⟨u,fun _ hz => w (a.spec hz).mem⟩
    · exact Or.inr z

variable [CurtainLaw N]

lemma entry : (A.sec m).DrawCurtain W e p F :=
  CurtainLaw.draws s h.toFestive (h.slide_entry s t b k d a f)
    L.base_mem (a.spec L.base_mem).mem (f.shows s.bench t.bench L.base_mem (a.spec L.base_mem))

lemma entry_inv [IsIso F] : W.DrawCurtain (A.sec m) p e (inv F) :=
  CurtainLaw.draws t k (h.slide_entry s t b k d a f).inv
    (a.spec L.base_mem).mem L.base_mem (f.shows s.bench t.bench L.base_mem (a.spec L.base_mem)).inv

end Scene.Carnival
end LatticeModifications
end OAI.NumberTheory.Langlands
