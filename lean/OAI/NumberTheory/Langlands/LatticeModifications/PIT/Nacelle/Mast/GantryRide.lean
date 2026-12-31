module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast.GantryStep
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Lifting to a ride by detection -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast
open DG Bench Thread Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {n : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {q : F.Prompt L n A} (m : Mast F.hedge q.c)

local notation "φ" => q.c.F
local notation "d" => q.c.active

variable {e : ActionA (F.V L n) A} {u : q.Cue e}
  (v : u.Plays) {r : ℕ} (w : F.studio.Valid L r)

section
omit [Serre.Available]
variable {C : Ac}
private lemma cancel {X Y Z : C} {f g : Mor X Y} {h : Mor Y Z} (p : h.SplitMono)
    (e : f ≫ₐ h = g ≫ₐ h) : f = g := by
  obtain ⟨j,w⟩ := p
  simpa only [Mor.seq_assoc,w,Mor.seq_aid] using congrArg (· ≫ₐ j) e

private lemma both {X Y Z W : C} (a : IsoA X Y) {g : Mor Y Z}
    (p : g.SplitMono) (b : IsoA Z W) : (a.hom ≫ₐ g ≫ₐ b.hom).SplitMono := by
  obtain ⟨j,w⟩ := p
  exact ⟨b.inv ≫ₐ j ≫ₐ a.inv, by
    rw [Mor.seq_assoc,Mor.seq_assoc,raₐ% IsoA.hom_inv,raₐ% w,IsoA.hom_inv]⟩
end

section
variable (s : q.Valid)
include s

private lemma row (x p h) : (q.row x p h).SplitMono :=
  both (q.ready.snap _ _ _) (s.liner.split ..) (q.c.tie _)

private lemma grow (u : q.Cue e) (x p h a) : (u.grow x p h a).SplitMono := by
  obtain ⟨j,w⟩ := row s x p h
  refine both ((u.mod p).move _ _).symm ⟨q.c.action.map j (aid a), ?_⟩ (q.c.zip.zip _ _)
  rw [← q.c.action.map_seq,w,Mor.aid_seq,q.c.action.map_aid]

open Folio.Prompt in
private lemma grow_edge (u : q.Cue e) {x y} (f : F.seeds.edge x y) (p a hx hy) :
    (q.Γ p).map (e.map (F.line L n f) (aid a)) ≫ₐ u.grow y p hy a =
      u.grow x p hx a ≫ₐ (d).wr (q.say f p hx hy) a := by
  apply ((u.mod p).move _ _).hom_isIso.cancel_left.mp
  erw [← raₐ% (u.mod p).natural,Cue.grow,Cue.grow,
    raₐ% IsoA.hom_inv, ← raₐ% q.c.action.map_seq,
    s.line f p hx hy,raₐ% q.c.action.map_seq]
  rw [Mor.seq_assoc,raₐ% IsoA.hom_inv,Mor.seq_assoc,
    ← s.good.active,q.c.zip.zip_right]

end

open Folio.Prompt in
private lemma grow_push (u : q.Cue e) (x) {a b} (f : Mor a b) (p hx) :
    (q.Γ p).map (e.map (aid _) f) ≫ₐ u.grow x p hx b =
      u.grow x p hx a ≫ₐ (d).wl _ ((φ).map f) := by
  apply ((u.mod p).move _ _).hom_isIso.cancel_left.mp
  erw [← raₐ% (u.mod p).natural,Cue.grow,Cue.grow, raₐ% IsoA.hom_inv,
    Mor.seq_assoc,raₐ% IsoA.hom_inv,Mor.seq_assoc,
    Active.wl_passive,q.c.zip.zip_left,
    ← raₐ% q.c.action.map_seq, ← raₐ% q.c.action.map_seq]
  simp

include v w

local notation "X" => F.X L n

private lemma inverse (x) {a b} {i : Mor (φ a) (φ b)} {j} {f g}
    (k : i ≫ₐ j = aid _) (h : u.Sees x i f) (l : u.Sees x j g) :
    f ≫ₐ g = aid _ := by
  apply v.detect
  refine (w.tail x).mono fun p hx => cancel (grow v.toValid u x p hx a) ?_
  rw [AF.map_seq,AF.map_aid,Mor.aid_seq,Mor.seq_assoc,l p hx,raₐ% h p hx,
    ← Active.wl_seq,k,Active.wl_aid,Mor.seq_aid]

attribute [local irreducible] Playbill.roll

private lemma couple (x a) :
    ∃ i : IsoA (e (X x) a) (X (m.plus x a)), ∀ p hx,
      (q.Γ p).map i.hom ≫ₐ q.row _ p (m.alive a x p hx) =
        u.grow x p hx a ≫ₐ m.strap x a p hx := by
  obtain ⟨f,h⟩ := v.static x _ (m.hom a)
  obtain ⟨g,k⟩ := v.static x _ (m.inv a)
  exact ⟨IsoA.trans ⟨f,g,inverse v w _ (m.iso a).hom_inv h k,
    inverse v w _ (m.iso a).inv_hom k h⟩ (u.sit x (m.proxy a)), fun p hx => by
    rw [IsoA.trans_hom,AF.map_seq,Mor.seq_assoc,v.seat x (m.proxy a) p (m.alive a x p hx)]
    exact (raₐ% h p hx) _⟩

private lemma detect {x y a b} (i : IsoA (e (X y) b) (X (m.plus y b)))
    {f g : Mor (e (X x) a) (X (m.plus y b))}
    (k : ∀ p, F.roll.live x p → ∀ hy,
      (q.Γ p).map f ≫ₐ q.row _ p (m.alive b y p hy) =
      (q.Γ p).map g ≫ₐ q.row _ p (m.alive b y p hy)) :
    f = g := by
  apply i.inv_isIso.cancel_right.mp
  apply v.detect
  refine ((w.tail x).and (w.tail y)).mono fun p ⟨hx,hy⟩ => ?_
  change (q.Γ p).map _ = _
  erw [AF.map_seq,AF.map_seq,cancel (row v.toValid ..) (k p hx hy)]

theorem rides [Rollout.Tools] :
    (m.car.deck (relief F.eff)).Rides (F.gen L n).trace e := by
  choose i hi using m.couple v w
  refine ⟨i, ?_, ?_⟩
  · intro x y f a
    let g := (m.car.deck (relief F.eff)).edge f a
    change e.map (F.line L n f) (aid a) ≫ₐ (i y a).hom =
      (i x a).hom ≫ₐ F.line L n g
    apply m.detect v w (i y a)
    intro p hx hy
    erw [AF.map_seq,AF.map_seq,Mor.seq_assoc,hi y a p hy,raₐ% grow_edge v.toValid u f p a hx hy,
      m.edge_sq v.toValid f a p hx hy]
    symm
    erw [Mor.seq_assoc,v.toValid.line g p (m.alive a x p hx),
      ← Mor.seq_assoc, hi x a p hx,Mor.seq_assoc]
    rfl
  · intro x a b f
    let g := (m.car.deck (relief F.eff)).push x f
    change e.map (aid _) f ≫ₐ (i x b).hom = (i x a).hom ≫ₐ F.line L n g
    apply m.detect v w (i x b)
    intro p hx _
    erw [AF.map_seq,AF.map_seq,Mor.seq_assoc,hi x b p hx,raₐ% grow_push u x f p hx,
      m.push_sq v.toValid x f p hx]
    symm
    erw [Mor.seq_assoc,v.toValid.line g p (m.alive a x p hx),
      ← Mor.seq_assoc, hi x a p hx,Mor.seq_assoc]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast
