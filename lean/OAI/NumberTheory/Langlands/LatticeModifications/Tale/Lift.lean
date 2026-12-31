module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival

/-! # Lifting via common edges -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open _root_.CategoryTheory DG PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

variable (a b)

def Together (x y : (F).seeds.Obj) (t u : (F).thread)
    (l : Mor (a.e.action ((F).X L m x) (c.via t)) (a.e.action ((F).X L m y) (c.via u)))
    (r : Mor (b.e.action ((F').X L m ((J).obj x)) (c.via t))
      (b.e.action ((F').X L m ((J).obj y)) (c.via u))) : Prop :=
  ∃ e : (F).seeds.edge ((F).plus x t) ((F).plus y u),
    l ≫ₐ (a.cue.sit y u).hom = (a.cue.sit x t).hom ≫ₐ (F).line L m e ∧
    r ≫ₐ (b.cue.sit ((J).obj y) u).hom =
      (b.cue.sit ((J).obj x) t).hom ≫ₐ (F').line L m ((J).map e)

structure Matched : Prop where
  smooth : (wheel a b j k).Smooth c.via
  link {x t u l r} : (wheel a b j k).link x l r → Together a b j k x x t u l r
  edge {x y} (e : (F).seeds.edge x y) (t) :
    Together a b j k x y t t
      (a.e.action.map ((F).line L m e) (aid _))
      (b.e.action.map ((F').line L m ((J).map e)) (aid _))

variable {a b j k}

private lemma access (h : a.Ready) (z) : ((F).scene L).Inner m (a.e.actor z) := by
  have i : c.Good := h.plays.good
  rcases (i.clear.rank_nn z).eq_or_lt with e|e
  · obtain ⟨_,hZ⟩ := Scene.tube_nonempty L
    have f := h.revel.factor z hZ
    erw [← e,Price.Factor.zero] at f
    exact .inr f
  · exact .inl ⟨_,fun _ hZ => Price.Factor.mk_shows (h.revel.factor z hZ) e⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Matched.lift [CanvasLaw] [SealLaw] (h : Matched a b j k)
    {d : ((F).venue L m).C ⟶ ((F').venue L m).C}
    (g : ((F).gen L m).post d.h ≅ ((F').gen L m).pre (J)) {r}
    (p : a.Ready) (q : b.Ready)
    (s : ((F).scene L).Runs m ((F').venue L m).P.price r d) :
    ∃ v, Copy a b j k d g v := by
  let i := acFunctor d.h
  let w := xport j k d g
  have nat {x y} (e : (F).seeds.edge x y) :
      i.map ((F).line L m e) ≫ₐ (w y).hom =
        (w x).hom ≫ₐ (F').line L m ((J).map e) :=
    g.hom.naturality e
  let tail (x : (F).seeds.Obj) (t : (F).thread) :=
    (i.iso (a.cue.sit x t)).trans (w ((F).plus x t))
  let app x t := (b.cue.sit ((J).obj x) t).trans (tail x t).symm
  have seat x t : (app x t).hom ≫ₐ (tail x t).hom =
      (b.cue.sit ((J).obj x) t).hom := by
    dsimp only [app,IsoA.trans_hom,IsoA.symm]
    erw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  have turn {x y t u l r} (z : Together a b j k x y t u l r) :
      r ≫ₐ (app y u).hom = (app x t).hom ≫ₐ i.map l := by
    clear_value app
    obtain ⟨e,l,r⟩ := z
    apply (tail y u).hom_isIso.cancel_right.mp
    erw [Mor.seq_assoc,seat,r, ← seat,Mor.seq_assoc, Mor.seq_assoc (app x t).hom (i.map _)]
    dsimp only [tail, IsoA.trans_hom, AF.iso]
    erw [Mor.seq_assoc, ← nat, ← raₐ% AF.map_seq, ← raₐ% AF.map_seq, l]
  let S₀ : (wheel a b j k).Spool i c.via :=
    ⟨app,fun l => turn (h.link l),fun e t => turn (h.edge e t)⟩
  obtain ⟨S,eq⟩ := Wheel.extend h.smooth S₀
  obtain ⟨T,sing⟩ := Wheel.tune h.smooth S w nat
  have a' : ((F).scene L).Acoustic m := p.valid.choose_spec.acoustic m
  have b' : ((F').scene L).Acoustic m := q.valid.choose_spec.acoustic m
  have u := Lab.Access.shows s
  obtain ⟨v,ev⟩ := (a'.audible (b'.ready.clear m)).move a.e b.e (OverAF.basic d.rep)
    (fun z => (access p z).comp u) (fun z => u.comp (access q z)) T
  refine ⟨v, S, fun x z => (congrArg IsoA.hom (ev x z)).trans (sing x z), fun x t => ?_⟩
  rw [eq]
  exact (seat x t).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
