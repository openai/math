module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.FlickerScore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Changing reels

Ticket score invariance under a paying addition. Either keep
the reel and vary the word, or vary the reel at fixed word.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open CategoryTheory.Langlands
open Supply PIT Filter
open scoped Ac

private theorem wr_swap {B : Bench} {p : Lamp B} (g : p.Good)
    {X : B.N} (P : p.Cut X) (D E : B.N) :
    (p.eval.map (tSwapRight X D E).hom).push (p.wr (p.wr P D) E) = p.wr (p.wr P E) D := by
  have le (D E) : (p.eval.map (tSwapRight X D E).hom).push (p.wr (p.wr P D) E) ≤
      p.wr (p.wr P E) D := by
    apply (p.eval.map_isIso (tAssoc X E D).hom_isIso).monic.push_le_push.mp
    rw [← Mor.seq_push, ← AF.map_seq, tSwapRight_assoc, AF.map_seq, Mor.seq_push,
      g.bright.wr_assoc, g.bright.wr_assoc]
    exact g.bright.wr_natural ..
  refine le_antisymm (le ..) ?_
  simpa only [← Mor.seq_push, ← AF.map_seq, tSwapRight_invol, AF.map_aid, Mor.aid_push]
    using (p.eval.map (tSwapRight X D E).hom).push_mono (le E D)

variable [Serre.Available.{0}]
variable {I J : Type} {M : Machine I} {L : Lamps M}
variable {t u : Ticket I}

private theorem admit_stitch {X Y D K N : Battery M}
    (g : ∀ i, (L i).Good) (h : t.Backs D u)
    {f : ∀ i, Mor (X i ⊗ₒ K i) (Y i ⊗ₒ N i)}
    (p : t.admits L f) :
    u.admits L (fun i => stitch (f i) (D i)) :=
  (Ticket.admit_iso (fun _ => IsoA.hom_isIso _)).seq
    ((p.wr h g).seq (Ticket.admit_iso (fun _ => IsoA.hom_isIso _)))

private theorem carry_stitch {X Y D K N : Battery M}
    {P : ∀ i, (L i).Cut (X i)} {Q : ∀ i, (L i).Cut (Y i)}
    (g : ∀ i, (L i).Good) (h : t.Backs D u)
    {f : ∀ i, Mor (X i ⊗ₒ K i) (Y i ⊗ₒ N i)}
    (p : t.carries L f (fun i => (L i).wr (P i) (K i)) (fun i => (L i).wr (Q i) (N i))) :
    u.carries L (fun i => stitch (f i) (D i))
      (fun i => (L i).wr ((L i).wr (P i) (D i)) (K i))
      (fun i => (L i).wr ((L i).wr (Q i) (D i)) (N i)) :=
  (Ticket.carry_exact (fun _ => wr_swap (g _) _ _ _)).seq
    ((p.wr h g).seq (Ticket.carry_exact (fun _ => wr_swap (g _) _ _ _)))

namespace Reel

variable [Finite J] {A B C X Y H : I → Tokens}
variable (r : Reel M J B) (d : Addition M C) {T : Frames L J X} {S : Frames L J H}

/-- Changing word at fixed reel. -/
public theorem move (g : ∀ i, (L i).Good)
    (words : ∀ᶠ i in t.U.f, CatWords (A i) (B i) (X i) ∧ CatWords (X i) (C i) (H i) ∧
      CatWords (A i) (C i) (Y i) ∧ CatWords (Y i) (B i) (H i))
    (hn : d.Normal t.U) (one : RankOne M t.U r.D) (w : u.Backs r.E t)
    (ha : t.admits L (d.action A Y)) (hb : d.Pays u T S) :
    t.score L (r.movie A T) = t.score L (r.movie Y S) := by
  rw [← t.score_blow (r.movie A T) g _ hn.1,
    ← t.score_blow (r.movie Y S) g _ hn.2]
  exact t.compare _ _ _
    (admit_stitch g (.self one) ha)
    (admit_stitch g w hb.sound)
    (fun j => words.mono fun _ h => cross_act _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)
    (fun j b => carry_stitch g w (hb.cost j b))

/-- Joining a pulse to this reel. -/
public theorem merge (g : ∀ i, (L i).Good)
    (words : ∀ᶠ i in t.U.f, CatWords (A i) (B i) (X i) ∧ CatWords (X i) (C i) (H i) ∧
      CatWords (B i) (C i) (Y i) ∧ CatWords (A i) (Y i) (H i))
    (hn : d.Normal t.U) (w : u.Backs r.E t) (hb : d.Pays u T S) :
    t.score L (r.movie A T) = t.score L ((r.join d Y).movie A S) := by
  rw [← t.score_blow (r.movie A T) g _ hn.1]
  refine t.compare _ (fun _ => (tAssoc ..).hom) (fun i =>
      stitch (d.action X H i) (r.E i) ≫ₐ (tAssoc ..).hom)
    (Ticket.admit_iso (fun _ => IsoA.hom_isIso _))
    ((admit_stitch g w hb.sound).seq (Ticket.admit_iso (fun _ => IsoA.hom_isIso _)))
    (fun j => words.mono fun i h => ?_)
    (fun j b => (carry_stitch g w (hb.cost j b)).seq
      (Ticket.carry_exact (fun i => (g i).bright.wr_assoc ..)))
  rw [← Mor.seq_assoc]
  exact join_act _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
