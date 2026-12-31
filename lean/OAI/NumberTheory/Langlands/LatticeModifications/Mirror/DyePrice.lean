module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.ViewPile
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.RotorKit

/-!
# Dye prices

Under specialization:
* Test prices drop on salable arrays.
* Receipts on ink specialize to stars!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Palet RotorSet TFun

variable {N N' C C' K : Ac.{0}} [Tensor N] [Tensor N'] [Tensor K]
variable [Abel C] [Measured C] [Abel C'] [Measured C']
variable {α ι κ : Type}

namespace Relay
variable {G : Palet N C} {H : Palet N' C'} (F : TFun N N')
variable (hr : ∀ V, H.rank (F V) = G.rank V)
include hr

theorem floats {E} (h : G.Floats E) : H.Floats (F E) := by
  obtain ⟨D,hD,⟨e⟩⟩ := h.absorb
  exact ⟨(hr E).trans h.rank, F D, (hr D).trans hD, ⟨(F.toAF.iso e).trans (F.mul ..).symm⟩⟩

theorem reads {P Y E} {p : Mor P (Y ⊗ₒ E)} {x : Spigot Y} (h : G.Reads E p x)
    {Y' E'} (q : Mor (F Y) Y') (e : IsoA (F E) E')
    {p' : Mor (F P) (Y' ⊗ₒ E')} (hp : F.Matches (aid _) (F.pairWire q e.hom) p p') :
    H.Reads E' p' (drop F q x) := by
  obtain ⟨w,hw,D,hD,i,j,sq⟩ := h
  let w' := w.map F.toSTFun
  have wt : F.Matches (aid _) (F.pairWire (aid _) (aid _)) w.val w'.val := by
    simp [w',Spigot.map,pairWire,Matches]
  let d := pair F (.refl (F w.carrier)) (.refl (F D))
  obtain ⟨_,hi⟩ := exists_iso F (.refl _) d i
  obtain ⟨_,hj⟩ := exists_iso F (.refl _) (pair F e d) j
  exact ⟨w', hw.map _ hr, F D, (hr D).trans hD, _, _,
    ((match_drop F q x).seq ((hj.wl q).seq (Matches.assoc ..).inv)).unique
      (hi.seq ((wt.wr (aid (F D))).seq ((Matches.assoc ..).seq (hp.wr d.hom))))
      (.aid _) sq⟩
end Relay

namespace Dye

variable {G : Palet N C} {L : Shop G}
variable {g : Gear}
variable (d : Dye L g.c)
variable {Y E : N} {Y' : g.N}
variable (q : IsoA (d.f Y) Y') (S : G.Cut (Y ⊗ₒ E))

def wet : g.c.Cut (Y' ⊗ₒ d.f E) :=
  g.c.map (d.f.pairWire q.hom (aid _)) (d.sp S)

theorem splash : g.c.Moves (d.sp S) (d.f.pairWire q.hom (aid _)) (d.wet q S) :=
  g.c.moves_map (d.sp S) (Relay.pair d.f q (.refl _)).hom_isIso

theorem star (hg : ∀ r : ℝ, 0 < r → ∃ M, g.c.rank M = r) (hL : L.Ready)
    {x : Spigot Y} (h : L.Receipt E S x) :
    g.g.Star (d.f E) (d.wet q S) (Relay.drop d.f q.hom x) := by
  let := semiRotorKit.{0,0}
  obtain ⟨D,P,hD,p,hp,s,r⟩ := h.voucher
  have m : g.c.map (d.f.map p) ⊤ = d.sp (G.wr S D) := by
    rw [← s]
    rcases hp with hp|hp
    · exact d.paid hp
    · rw [G.map_top hp,g.c.map_top (d.f.map_isIso hp),top]
  let a := d.f.pairWire (d.f.pairWire q.hom (aid (d.f E))) (aid (d.f D))
  let p' := d.f.map p ≫ₐ a
  have hp' : d.f.Matches (aid _) a p p' := (Mor.aid_seq _).symm
  have ap := (d.moves_wr h.sal D).inv.seq ((d.splash q S).wr (d.f D))
  have mp : g.c.map p' ⊤ = g.c.wr (d.wet q S) (d.f D) := by
    unfold p'
    rw [Palet.map_seq,m]
    exact ap.eq
  have he := Relay.floats d.f d.rank (hL.floats h.rank)
  have hd := Relay.floats d.f d.rank (hL.floats hD)
  apply Gadget.Star.drop hd.rank he
  rw [Palet.swell, ← mp, ← Palet.map_seq]
  exact Gadget.star_of_rotor hg (he.tensor hd)
    (Relay.reads d.f d.rank r q.hom (Relay.pair d.f (.refl _) (.refl _))
      (hp'.seq (Matches.assoc ..)))

end Dye

namespace Dye

variable {G : Palet N C} {H : Palet N' C'} {L : Shop G}
variable {J : TFun K N} {J' : TFun K N'}
variable (d : Dye L H) (c : Relay.Clasp d.f J J')
variable {Y : α → K} {X : ι → K} {Z : κ → K} {b : Board Y X Z}
variable [Finite α] [Finite ι] [Finite κ]

theorem pay (hb : b.Valid)
    (x : ∀ j, Spigot (J (Y j))) (hx : ∀ j, G.rank (x j).carrier = 1)
    {s : ∀ i, G.Cut (J (X i))} {t : ∀ k, G.Cut (J (Z k))}
    (hs : ∀ i, L.sal (s i)) (ht : ∀ k, L.sal (t k))
    {s' : ∀ i, H.Cut (J' (X i))} {t' : ∀ k, H.Cut (J' (Z k))}
    (ms : ∀ i, H.Moves (d.sp (s i)) (c.pin _).hom (s' i))
    (mt : ∀ k, H.Moves (d.sp (t k)) (c.pin _).hom (t' k)) :
    (b.map J').pay H s' t' (fun j => c.drop (x j)) / H.W ≤
      (b.map J).pay G s t x / G.W := by
  let D := (Mixer.make x).C
  rw [Relay.price c hb x (fun j => (d.rank _).trans (hx j)) s' t'
    (fun i => d.sp (G.wr (s i) D)) (fun k => d.sp (G.wr (t k) D))
    (fun i => (d.moves_wr (hs i) D).inv.seq ((ms i).wr _))
    (fun k => (d.moves_wr (ht k) D).inv.seq ((mt k).wr _))]
  exact d.charge (fun i => L.wr (hs i) D) (fun k => L.wr (ht k) D) _

end Dye

namespace Depot

variable {G : Palet N C} {D : Depot G}
variable {J : TFun K N} (s : D.Script J)

theorem charge [Finite ι] [Finite κ] {X : ι → D.cat} {Z : κ → D.cat}
    (S : ∀ i, D.g.Cut (X i)) (f : ∀ k i, Mor (X i) (Z k)) (T : ∀ k, D.g.Cut (Z k)) :
    G.charge S (fun k i => D.ink.incl.map (f k i)) T = D.g.charge S f T :=
  (cost_compile D.ink.incl f).symm

theorem ink_pair (X Y : D.cat) :
    D.ink.inclT.pairWire (aid (D.ink.incl X)) (aid (D.ink.incl Y)) = aid _ := by
  change aid _ ≫ₐ _ = _
  erw [tMap_aid,Mor.aid_seq]; rfl

@[instance_reducible]
def Script.clasp : Relay.Clasp D.ink.inclT s.write J where
  pin V := .refl (J V)
  square f := by
    change J.map f ≫ₐ aid _ = aid _ ≫ₐ J.map f
    simp
  mul V W := by
    change (J.mul V W).hom ≫ₐ aid _ =
      D.ink.inclT.pairWire (aid _) (aid _) ≫ₐ (J.mul V W).hom
    erw [ink_pair,Mor.aid_seq,Mor.seq_aid]

theorem drop_ink {V : K} (x : Spigot (J V)) (h : D.ink.allows x.val) :
    s.clasp.drop (D.inkSpigot x h) = x := by
  change (⟨x.carrier, x.val ≫ₐ D.ink.inclT.pairWire (aid _) (aid _)⟩ : Spigot _) = _
  erw [ink_pair,Mor.seq_aid]
  rfl

theorem ink_moves (X : K) (T : D.cat) (U : G.Cut (J X)) :
    G.Moves (D.g.wr (X := s.write X) U T)
      (D.ink.inclT.pairWire (s.clasp.pin X).hom (aid (D.ink.inclT T))) (G.wr U (D.ink.inclT T)) := by
  change G.Moves _ (D.ink.inclT.pairWire (aid _) (aid _)) _
  erw [ink_pair]
  exact G.moves_aid (G.wr U _)

theorem ink_pay [Finite α] [Finite ι] [Finite κ]
    {Y : α → K} {X : ι → K} {Z : κ → K} {b : Board Y X Z}
    (hb : b.Valid) (x : ∀ j, Spigot (J (Y j))) (hx : ∀ j, G.rank (x j).carrier = 1)
    (h : ∀ j, D.ink.allows (x j).val)
    (A : ∀ i, G.Cut (J (X i))) (B : ∀ k, G.Cut (J (Z k))) :
    (b.map s.write).pay D.g A B (fun j => D.inkSpigot (x j) (h j)) = (b.map J).pay G A B x := by
  let y : ∀ j, Spigot (s.write (Y j)) := fun j => D.inkSpigot (x j) (h j)
  let T := (Mixer.make y).C
  have r := Relay.price (g := G) s.clasp hb y hx A B _ _
    (fun i => ink_moves s (X i) T (A i)) (fun k => ink_moves s (Z k) T (B k))
  have e : (fun j => s.clasp.drop (y j)) = x := funext fun j => drop_ink s _ _
  rw [e] at r
  exact (r.trans (charge ..)).symm

end Depot
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
