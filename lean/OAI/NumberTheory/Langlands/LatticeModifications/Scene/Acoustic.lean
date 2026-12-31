module

public import OAI.NumberTheory.Langlands.LatticeModifications.Access
public import OAI.NumberTheory.Langlands.DG.Booth
import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight
import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Lifting transformations from seed data

Use Seal and orthogonality. Negative Hom across generators vanishes
when placed pairwise within a band of width one.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene
open Lab _root_.CategoryTheory DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D]

/-- Generator pairs admit a unit band. -/
structure Acoustic (A : Scene L) (m : Seal.Mode) : Prop where
  ready : A.Ready
  narrow (i j : A.seed.Obj) :
    ∃ z ∈ L.tube, ∃ p, ((A.sec m).P.price z).High p ((A.gen m).obj i) ∧
      ((A.sec m).P.price z).Low (p+1) ((A.gen m).obj j)

namespace Acoustic
variable (s : A.Acoustic m)
include s

lemma neg {F G : Enh (A.sec m).C D} (o : (A.seal m).Orth F G) (i j) :
    Subsingleton ((D.hom (F.ob ((A.gen m).obj i)) (G.ob ((A.gen m).obj j))).H (-1)) := by
  let x := (A.gen m).obj i
  let y := (A.gen m).obj j
  obtain ⟨z,hz,p,h,k⟩ := s.narrow i j
  have hs := (((A.sec m).P.price z).high_susp ((A.sec m).C.susp_S x)).mpr h
  rw [A.price_eq m hz] at hs k
  let l := DGCat.Shift.source (n := -1) (D.shift (F.ob x) 1) (G.ob y)
  refine ⟨fun a b => l.injective ?_⟩
  apply (cancel_epi (F.shiftMap 1 x)).mp
  exact (o _ hs k _).trans (o _ hs k _).symm

section
-- Definitional equality through restriction to the seed graph
set_option backward.isDefEq.lazyProjDelta false
omit s [Stable D] in
private lemma transfer {C : DGCat.{0}} {Q : Graph} (X : Diag Q.shape C)
    {P : Enh C D → Prop}
    (bij : ∀ {F G}, P F → P G →
      Function.Bijective (fun u : F ⟶ G => (X.pre D).h.map u))
    (neg : ∀ {F G}, P F → P G → ∀ i j,
      Subsingleton ((D.hom (F.ob (X.ob i)) (G.ob (X.ob j))).H (-1))) :
    Audible X.sketch P := by
  constructor
  · intro F G f g u v h
    apply (bij f g).1
    refine Q.ext_of_neg ?_ ?_
    · intro i j _; exact neg f g i j
    intro i
    rw [atV_pre,atV_pre]
    exact h i
  · intro F G f g t
    obtain ⟨b,k⟩ := Q.full (X := F.comp X) (Y := G.comp X) t.app (fun e => by
      rw [DGCat.Obj.comp_arm, DGCat.Obj.comp_arm]
      exact t.naturality e)
    obtain ⟨u,rfl⟩ := (bij f g).2 b
    exact ⟨u,fun i => (atV_pre X u i).symm.trans (k i)⟩

variable [SealLaw]

attribute [local irreducible] Strict.h DGCat.Obj.pre

lemma audible_of {P : Enh (A.sec m).C D → Prop}
    (echo : ∀ {F}, P F → (A.seal m).Echo m F)
    (orth : ∀ {F G}, P F → P G → (A.seal m).Orth F G) :
    Audible (A.gen m) P := by
  let X : Diag A.seed.shape (A.sec m).C := (A.seal m).gen
  exact transfer (P := P) X (fun f g => (s.ready.spec m).bijective (echo f) (echo g) (orth f g))
    (fun f g => s.neg (orth f g))

end
variable [SealLaw]
variable {q : Prices ι D}

lemma audible (c : L.Clear m q) : Audible (A.gen m) (A.Entry m q) :=
  s.audible_of (entry_echo c) entry_orth

lemma booth {r} {i : (A.sec m).C ⟶ D} (c : L.Clear m q) (hi : A.Runs m q r i) :
    Booth (OverAF.basic i.rep) (A.gen m) (A.Inner m) (A.Entry m q) where
  inner := s.audible (s.ready.clear m)
  outer := s.audible c
  see h := h.comp (Access.shows hi)
  id := Access.id _
  seq f g := f.comp g
  iso := by
    intro x y f h
    obtain ⟨z,hz⟩ := tube_nonempty L
    have := (hi hz).reflectsIsomorphisms
    let X : (A.sec m).C.Obj := x
    let Y : (A.sec m).C.Obj := y
    let g : X ⟶ Y := f
    have : IsIso (i.h.map g) := ⟨h⟩
    exact (isIso_of_reflects_iso g i.h).1
  sharp := by
    intro j k _ F G h g
    obtain ⟨z,hz,p,a,b⟩ := s.narrow j k
    change Function.Injective (i.h.map (X := F.ob _) (Y := G.ob _))
    intro x y he
    rw [← sub_eq_zero]
    exact (hi hz).display'.short_zero (h.high hz a) (g.low hz b)
      (by rw [Functor.map_sub,he,sub_self])

variable {B : Ac.{0}} [Tensor B]

/-- Move by checking on seeds. -/
lemma move (c : L.Clear m q)
    (p : Performance (A.sec m).C B) (t : Performance D B)
    (hp : ∀ b, A.Inner m (p.actor b))
    (ht : ∀ b, L.Access q q (t.actor b))
    {i : (A.sec m).C ⟶ D} {r} (hi : A.Runs m q r i)
    (a : Tune (A.gen m) p.action t.action (acFunctor i.rep.h)) :
    Nonempty (p.action.Move t.action (acFunctor i.rep.h)) := by
  have h := Access.shows hi
  exact ((s.audible c).move p t (OverAF.basic i.rep)
    (fun b => (hp b).comp h) (fun b => h.comp (ht b)) a).nonempty

end Acoustic
end OAI.NumberTheory.Langlands.LatticeModifications.Scene
