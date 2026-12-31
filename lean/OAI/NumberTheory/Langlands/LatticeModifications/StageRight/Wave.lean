module
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
public import OAI.NumberTheory.Langlands.Active.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import OAI.NumberTheory.Langlands.StockVault
import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Surge
import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Paint
import OAI.NumberTheory.Langlands.Gleam
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Tremolo from static credentials -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma grid {C : Ac.{0}} {x y z w X Y Z W : C}
    {a : Mor x y} {b : Mor y w} {c : Mor x z} {d : Mor z w}
    {i : Mor x X} {j : Mor y Y} {k : Mor z Z} {l : Mor w W}
    {a' : Mor X Y} {b' : Mor Y W} {c' : Mor X Z} {d' : Mor Z W}
    (b₁ : b ≫ₐ l = j ≫ₐ b') (c₁ : c ≫ₐ k = i ≫ₐ c')
    (a₁ : a ≫ₐ j = i ≫ₐ a') (d₁ : d ≫ₐ l = k ≫ₐ d')
    (e : a' ≫ₐ b' = c' ≫ₐ d') :
    (a ≫ₐ b) ≫ₐ l = (c ≫ₐ d) ≫ₐ l := by
  rw [Mor.seq_assoc,Mor.seq_assoc,b₁,d₁,raₐ% a₁,raₐ% c₁,e]

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}
variable {r : Rig W j} {z : W.A.Zoom (len A)}

local notation "G" => r.gauge L m
local notation "g" => Scene.gen (U.stage L) m
local notation "X" => Graph.Rep.pre g j

open Filter Encore

omit [Db.Law] in
lemma spark (d : W.stored.vault.Deep (len A)) {β} (h : S.Bank β)
    {x y} (l : len A x = len A y) : Nonempty (Spark W β x y) := by
  have get t : ∃ i : IsoA (W.F x) (W.F y), W.stored.Supports β i.hom ∧
      (S.Tiny t → W.stored.Supports (β \ t) i.hom) := by
    by_cases k : S.Tiny t
    · obtain ⟨_,h,_⟩ := d.iso (h.sdiff k) l
      exact ⟨_, W.stored.vault.mono sdiff_le _ h,fun _ => h⟩
    · obtain ⟨_,h,_⟩ := d.iso h l
      exact ⟨_,h,fun t => (k t).elim⟩
  choose i h k using get
  exact ⟨⟨i,h,fun _ v => (S.eventually_tiny.and v.eventually_le).mono
    fun t ⟨u,p⟩ => (k t u).mono (sdiff_le_sdiff le_rfl p)⟩⟩

variable {a b : A}

omit [Db.Law] [Abel A] [Measured A] in
lemma Spark.commute {β} (e : Spark W β a b) {c d} (f : W.arr c d) :
    ∀ᶠ t in S.tails, W.A.Commute f (e.arc t).hom := by
  obtain ⟨_,l,k⟩ := W.stored.exists_tiny f
  exact (e.fresh _ l).mono fun _ h => k.commute h disjoint_sdiff_self_right

namespace Player

variable {s : r.Start L m} {k : Key z} {P : Player s k}

private lemma grow_edge {x y} (u : J.edge x y) (p h l a) :
    ((G).Γ p).map (P.act.map ((X).speak u) (aid a)) ≫ₐ (P.grow y p l a).hom =
      (P.grow x p h a).hom ≫ₐ W.A.wr (r.edge u p h l) a := by
  obtain ⟨_,rfl⟩ := Load.covers r
  exact overtone_change (P.mod p) z.zip z.as_active (edge s u p h l) a

namespace Anchors
variable (h : P.Anchors) (l : ∀ x, U.test.Tail (U.roll.live x))
include h l

lemma inverse {x} {f : W.arr a b} {u v w}
    (k : P.Sees x f u) (j : P.Sees x w v) (r : f ≫ₐ w = aid _) :
    u ≫ₐ v = aid _ := by
  apply h.detect
  refine (l _).mono fun p hp => (P.grow x p hp a).hom_isIso.cancel_right.mp ?_
  erw [AF.map_seq, Mor.seq_assoc, j p hp,raₐ% k p hp,
    ← Active.wl_seq,r,Active.wl_aid, AF.map_aid,Mor.aid_seq,Mor.seq_aid]

lemma lift_iso (x) (i : IsoA (W.F a) (W.F b)) (p : W.stored.Supports r.bank i.hom) :
    ∃ j : IsoA (P.act ((X).seat x) a) (P.act ((X).seat x) b), P.Sees x i.hom j.hom := by
  obtain ⟨_,q⟩ := h.static x _ p
  obtain ⟨_,t⟩ := h.static x _ p.inv
  exact ⟨⟨_,_, h.inverse l q t i.hom_inv, h.inverse l t q i.inv_hom⟩,q⟩

variable [SealLaw] [DirectedStore S]
    (rs : ((U.stage L).gen m).Resolves j) (ac : (U.stage L).Acoustic m) (good : r.Good)
    (inner : ∀ a, (U.stage L).Inner m (P.showpiece.actor a))
    (e : Spark W r.bank a b)

include good

attribute [local irreducible] Studio.Gauge.Γ Scene.sec Scene.gen
include rs ac inner in
lemma tremolo : ∃ u, Tremolo P.showpiece a b S.tails u ∧
    ∀ x, ∀ᶠ t in S.tails, P.Sees x (e.arc t).hom (u t ((X).seat x)).hom := by
  choose v d using fun t x => h.lift_iso l x _ (e.banked t)
  obtain ⟨u,p,q⟩ := surge S.stageMist ac rs _ inner a b v (by
    intro x y f
    obtain ⟨_,n,c⟩ := good.thin f
    refine (e.fresh _ n).mono fun t k => h.detect _ _ ?_
    refine ((l (j.obj x)).and (l (j.obj y))).mono fun p ⟨r,s⟩ => ?_
    have c := (c p r s).commute k
      (disjoint_sdiff_self_right.sup_left (disjoint_compl_left.mono_right sdiff_le))
    apply (P.grow y p s b).hom_isIso.cancel_right.mp
    erw [AF.map_seq, AF.map_seq _ (v t x).hom]
    exact grid (d t y p s) (d t x p r)
      (grow_edge (P := P) f p r s a) (grow_edge (P := P) f p r s b) c.eq)
  exact ⟨u,p,fun x => (q x).mono fun t i => i.symm ▸ d t x⟩

variable (deep : W.stored.vault.Deep (len A))
include deep rs ac inner

theorem tuned : ∃ u, P.Tuned e u := by
  obtain ⟨u,t,v⟩ := h.tremolo l rs ac good inner e
  have acted x c : ∀ᶠ i in S.tails, ∀ p h,
      Note (P.mod p) z.zip W.A (P.grow x p h c).hom (e.arc i).hom (u i _).hom := by
    obtain ⟨c',y,a,⟨w⟩⟩ := good.supply x c
    obtain ⟨i,n,_⟩ := deep.iso good.bank a
    obtain ⟨i',m⟩ := h.lift_iso l x i n
    obtain ⟨j,q⟩ := h.seat w
    filter_upwards [t.natural (i'.hom ≫ₐ j.hom),e.commute i.hom,v y] with _ r d b
    intro p h
    have l := (w.live _).mp h
    let α := (W.A.wlIso _ i).trans (W.F.iso (w.step p h l))
    have sq : ((G).Γ p).map (i'.hom ≫ₐ j.hom) ≫ₐ (s.frame y p l).hom =
        (P.grow x p h c).hom ≫ₐ α.hom := by
      erw [AF.map_seq, Mor.seq_assoc,q p h l, ← Mor.seq_assoc,m p h,Mor.seq_assoc]
      rfl
    exact Note.pull z.as_active sq ⟨_,α.hom_inv⟩
      ((d.wl_left _).seq_left (Active.Commute.passive_left ..)) r (b p l)
  refine ⟨u,t,v,acted,?_⟩
  intro x p l y c j w i
  let β := i.symm.trans ((((G).Γ p).iso j).trans (P.grow x p l c))
  filter_upwards [acted x c,t.natural j.hom,e.commute β.hom] with _ a n d
  have sq : ((G).Γ p).map j.hom ≫ₐ (P.grow x p l c).hom = i.hom ≫ₐ β.hom := by
    change _ = i.hom ≫ₐ i.inv ≫ₐ _
    erw [raₐ% IsoA.hom_inv]
    rfl
  exact Note.pull z.as_active sq ⟨_,β.hom_inv⟩ d n (a p l)

theorem wave : ∃ q : Mist, ∀ {a b}, len A a = len A b →
    q.Like (P.showpiece.actor a) (P.showpiece.actor b) := by
  refine ⟨S.stageMist,fun {a b} n => ?_⟩
  obtain ⟨e⟩ := spark deep good.bank n
  obtain ⟨u,t,_⟩ := h.tremolo l rs ac good inner e
  apply ac.like _ _ inner a b (fun i _ => u i _)
  intro x y f
  have w := t.natural ((g).speak f)
  simp only [Performance.action,Orch.action_aid] at w
  exact w

end Anchors
end Player
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
