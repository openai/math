module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas
public import OAI.NumberTheory.Langlands.LatticeModifications.Ballet

/-! # From rehearsal to choreography -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ballet

open _root_.CategoryTheory DG Filter Orch Active Bench Thread
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B C : Ac.{0}} [Tensor B]
  {i : (A.sec m).C ⟶ D}
  {t : Concert D B}
  {F : AF B C} {M : Type}
  {T : Orch C B} {s : T.Sound}
  {c : Camera t.data T M}
  {z : (ActionA.regular B).ModData (T.action s) F}
  {I : Type} {U : UFrame I} {Q : I → Bench} {r : A.seed.Carriage (thread U Q)}
  (R : Renderer U Q F)
  {live : A.seed.Obj → M → Prop}
  (p : Ballet r c.test live)

variable
  (row : ∀ x n l, Mor (c.obs n (acFunctor i.rep.h ((A.gen m).seat x)))
    (F (R.via (p.w x n l))))

abbrev pas : Scene.Pas (F := F) i c r R.via.toAF :=
  ⟨live, fun x n l => R.via (p.w x n l), row, fun x a n l k => R.pass a (p.step x a n l k)⟩

abbrev script : (pas R p row).Script where
  edge e n l k := R.showArr (p.edge e n l k)
  test x _ _ u l k := R.showArr (p.ray x u l k)

variable {V : z.active.Vault (rooms U Q)} {rank}

lemma choreography (k : p.Sound) (h : R.Clear V rank) :
    (pas R p row).Choreography V p.region (script R p row) where
  bank := k.bank
  live := k.sat
  edge e := by
    obtain ⟨t,ht,g⟩ := k.edge e
    exact ⟨_,ht,fun n l b => V.mono le_sup_left _ (h.holds (g n l b))⟩
  test x _ _ u l b := h.holds (k.ray x u l b)
  spectate e a n l b u v := h.toGenuine.swap (k.swap e a n l b u v)
  natural x a _ _ u l b f g := h.toGenuine.swap (k.natural x a u l b f g)
  push x _ _ f n l b g := by
    have a := h.toGenuine.cross (k.push x f n l b g)
    rw [h.passive] at a
    exact a
  out x a g hg := by
    obtain ⟨f,hf,e⟩ := h.lift k.bank
      ((V.bank _).seq hg ((V.bank _).map R.via.unit.hom))
    obtain ⟨u,hu⟩ := k.out x a f hf
    exact ⟨u,fun n b l => h.toGenuine.out e (hu n b l)⟩
  enter x a g hg := by
    obtain ⟨f,hf,e⟩ := h.lift k.bank
      ((V.bank _).seq ((V.bank _).map R.via.unit.inv) hg)
    obtain ⟨u,hu⟩ := k.enter x a f hf
    exact ⟨u,fun n l b => h.toGenuine.enter e (hu n l b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ballet
