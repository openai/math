module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Twins
public import OAI.NumberTheory.Langlands.TFun.Bridle

/-!
# Board under transport

A board can be used after a tensor functor, with the same placements;
prices there can be computed simply on the transported arrows and
passive cuts.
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

variable (F : TFun N N')
variable {X Y Z : N} {X' Y' Z' : N'}

abbrev pair (p : IsoA (F X) X') (q : IsoA (F Y) Y') : IsoA (F (X ⊗ₒ Y)) (X' ⊗ₒ Y') :=
  (F.mul ..).symm.trans (p.tensor q)

theorem exists_iso (p : IsoA (F X) X') (q : IsoA (F Y) Y') (e : IsoA X Y) :
    ∃ e' : IsoA X' Y', F.Matches p.hom q.hom e.hom e'.hom := by
  refine ⟨p.symm.trans ((F.toAF.iso e).trans q), ?_⟩
  exact (p.hom_inv_seq _).symm

@[instance_reducible]
def drop (p : Mor (F Y) Y') (x : Spigot Y) : Spigot Y' :=
  ⟨F x.carrier, F.map x.val ≫ₐ F.pairWire p (aid _)⟩

theorem match_drop (p : Mor (F Y) Y') (x : Spigot Y) :
    F.Matches (aid _) (F.pairWire p (aid _)) x.val (drop F p x).val :=
  (Mor.aid_seq _).symm

section
variable {F}
variable {p : Mor (F Y) Y'} {q : Mor (F X) X'}
variable {f : Mor X (Y ⊗ₒ X)} {f' : Mor X' (Y' ⊗ₒ X')}

theorem match_pad (h : F.Matches q (F.pairWire p q) f f') (r : Mor (F Z) Z') :
    F.Matches (F.pairWire q r) (F.pairWire p (F.pairWire q r)) (pad f _) (pad f' _) :=
  (h.wr r).seq (Matches.assoc ..)

theorem match_last (h : F.Matches q (F.pairWire p q) f f') (r : Mor (F Z) Z') :
    F.Matches (F.pairWire r q) (F.pairWire p (F.pairWire r q)) (Mixer.last f _) (Mixer.last f' _) :=
  (Matches.braid ..).inv.seq ((match_pad h r).seq ((Matches.braid ..).wl p))

theorem carries (h : F.Matches q (F.pairWire p q) f f') {r : Mor (F Z) Z'}
    {g g' v v'} (hg : F.Matches r (F.pairWire p r) g g') (hv : F.Matches q r v v')
    (hq : q.IsIso) (t : Carries v f g) :
    Carries v' f' g' :=
  (hv.seq hg).unique (h.seq (hv.wl p)) hq t

end

section
variable {Y : α → N} {Y' : α → N'}
variable (p : ∀ j, Mor (F (Y j)) (Y' j)) (r : Mixer Y)

@[instance_reducible]
def mix : Mixer Y' :=
  ⟨F r.C, fun i => (drop F (p i) ⟨_,r.send i⟩).val⟩

theorem match_send (i) :
    F.Matches (aid _) (F.pairWire (p i) (aid _)) (r.send i) ((mix F p r).send i) :=
  match_drop F (p i) ⟨_,r.send i⟩

theorem split {j x} (h : r.Split j x) :
    (mix F p r).Split j (drop F (p j) x) := by
  obtain ⟨D,e,hg,h⟩ := h
  obtain ⟨e',he⟩ := exists_iso F (.refl _) (pair F (.refl _) (.refl _)) e
  refine ⟨F D,e',?_,fun i hi => ?_⟩
  · exact carries (match_send F p r j)
      (match_last (match_drop F (p j) x) (aid (F D))) he (.aid _) hg
  · obtain ⟨w,k⟩ := h i hi
    exact ⟨_, carries (match_send F p r i)
      (match_pad (match_drop F (p i) ⟨_,w⟩) (aid _)) he (.aid _) k⟩

theorem runs (g : Palet N' C') [Finite α] {x : ∀ j, Spigot (Y j)}
    (hx : ∀ j, g.rank (F (x j).carrier) = 1) :
    (mix F p (Mixer.make x)).Runs g.rank (fun j => drop F (p j) (x j)) := by
  let R (D : N) := g.rank (F D)
  have h : Spigot.IsRank R := {
    nonneg _ := g.isRank.nonneg _
    iso e := g.isRank.iso (F.toAF.iso e)
    bip _ _ := (g.isRank.iso (F.toAF.bipIso ..)).trans (g.isRank.bip ..)
    tensor _ _ := (g.isRank.iso (F.mul ..).symm).trans (g.isRank.tensor ..)
  }
  have k := Mixer.make_runs (x := x) h ((g.isRank.iso F.unit.symm).trans g.unit_rank) hx
  exact ⟨k.one,hx,fun i => split F p _ (k.split i)⟩

end

structure Clasp (J : TFun K N) (J' : TFun K N') where
  pin (V : K) : IsoA (F (J V)) (J' V)
  square {V W : K} (a : Mor V W) :
    F.Matches (pin V).hom (pin W).hom (J.map a) (J'.map a)
  mul (V W : K) :
    F.Matches (F.pairWire (pin V).hom (pin W).hom) (pin (V ⊗ₒ W)).hom
      (J.mul V W).hom (J'.mul V W).hom

variable {F}
variable {J : TFun K N} {J' : TFun K N'}

@[instance_reducible]
def ofTI (e : TI (J.seq F) J') : Clasp F J J' where
  pin := e.app
  square := e.natural
  mul V W := by
    unfold Matches pairWire
    apply (F.mul ..).hom_isIso.cancel_left.mp
    rw [Mor.seq_assoc, (F.mul ..).hom_inv_seq, ← Mor.seq_assoc]
    exact e.mul V W

variable (c : Clasp F J J')
variable {Y : α → K} {X : ι → K} {Z : κ → K}

theorem trace (r : Mixer (fun j => J (Y j))) {V W : K} (t : BTrace Y V W) :
    F.Matches (F.pairWire (c.pin V).hom (aid _)) (F.pairWire (c.pin W).hom (aid _))
      ((t.map J).eval r)
      ((t.map J').eval (mix F (fun j => (c.pin (Y j)).hom) r)) := by
  induction t with
  | zero => exact Matches.zero ..
  | const a => exact (c.square a).wr _
  | step j a =>
    exact ((match_send F (fun j => (c.pin (Y j)).hom) r j).wl _).seq
      ((Matches.assoc ..).inv.seq (((c.mul ..).seq (c.square a)).wr _))
  | sub _ _ ih il => exact ih.sub il
  | seq _ _ ih il => exact ih.seq il

end Relay

theorem BTrace.map_fits (F : TFun N N') {Y : α → N} {V W : N} (t : BTrace Y V W)
    {j a b} (h : t.Fits j a b) :
    (t.map F).Fits j a b := by
  induction t generalizing a b with
  | zero | const | step => exact h
  | sub _ _ ih il =>
    rw [Fits] at h
    exact ⟨ih h.1, il h.2⟩
  | seq _ _ ih il =>
    rw [Fits] at h
    obtain ⟨c,x,y,k,l⟩ := h
    exact ⟨c,x,y,ih k,il l⟩

namespace Board

variable {Y : α → N} {X : ι → N} {Z : κ → N} {b : Board Y X Z}

theorem Valid.map (hb : b.Valid) (F : TFun N N') :
    (b.map F).Valid := by
  intro j
  obtain ⟨a,z,h⟩ := hb j
  exact ⟨a,z,fun k i => (b.entry k i).map_fits F (h k i)⟩

variable [Finite α] [Finite ι] [Finite κ] {g : Palet N C}
variable (s : ∀ i, g.Cut (X i)) (t : ∀ k, g.Cut (Z k))

theorem pay_eq_test {x : ∀ j, Spigot (Y j)} {r : Mixer Y}
    (hb : b.Valid) (h : r.Runs g.rank x) :
    b.pay g s t x = b.test g s t r :=
  let l := Mixer.make_runs g.isRank g.unit_rank h.single
  have k (j) : g.Beats (x j) (x j) := ⟨h.single _,h.single _,fun _ _ _ => le_rfl⟩
  le_antisymm (test_le hb h l k s t) (test_le hb l h k s t)

theorem pay_le {x y : ∀ j, Spigot (Y j)} (hb : b.Valid) (h : ∀ j, g.Beats (x j) (y j)) :
    b.pay g s t y ≤ b.pay g s t x :=
  test_le hb (Mixer.make_runs g.isRank g.unit_rank (fun j => (h j).rank))
    (Mixer.make_runs g.isRank g.unit_rank (fun j => (h j).rank')) h s t

end Board

namespace Relay

variable {F : TFun N N'} {J : TFun K N} {J' : TFun K N'} {g : Palet N' C'}
variable {Y : α → K} {X : ι → K} {Z : κ → K} {b : Board Y X Z}
variable [Finite α] [Finite ι] [Finite κ]

def Clasp.drop (c : Clasp F J J') {V : K} (x : Spigot (J V)) : Spigot (J' V) :=
  Relay.drop F (c.pin V).hom x

theorem price (c : Clasp F J J') (hb : b.Valid)
    (x : ∀ j, Spigot (J (Y j))) (hx : ∀ j, g.rank (F (x j).carrier) = 1)
    (s : ∀ i, g.Cut (J' (X i))) (t : ∀ k, g.Cut (J' (Z k))) :
    let r := Mixer.make x
    ∀ (s₀ : ∀ i, g.Cut (F (J (X i) ⊗ₒ r.C))) (t₀ : ∀ k, g.Cut (F (J (Z k) ⊗ₒ r.C))),
      (∀ i, g.Moves (s₀ i) (F.pairWire (c.pin _).hom (aid _)) (g.wr (s i) (F r.C))) →
      (∀ k, g.Moves (t₀ k) (F.pairWire (c.pin _).hom (aid _)) (g.wr (t k) (F r.C))) →
      (b.map J').pay g s t (fun j => c.drop (x j)) =
        g.charge s₀ (fun k i => F.map (((b.map J).entry k i).eval r)) t₀ := by
  intro r s₀ t₀ hs ht
  exact (Board.pay_eq_test s t (hb.map J')
    (runs F (fun j => (c.pin (Y j)).hom) g (x := x) hx)).trans
    (charge_eq hs ht (fun k i => trace c r (b.entry k i))).symm

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
