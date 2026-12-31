module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Shear
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Enlarge

/-!
# The cell rectangle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K]

namespace Shear

open Problem

variable {m : Mill K Badge} {w : Swap m}
    {k : Key m} {k' : Key w.issue}
    {E : K} {c : Cell Badge}

variable (i : IsoA (m.car c.G ⊗ₒ E) (w.issue.car c.G))

private def x : Mor ((m.cell c).col ⊗ₒ E) (w.issue.cell c).col :=
  expand (fun _ => (term i c.A).hom)

private def y : Mor ((m.cell c).row ⊗ₒ E) (w.issue.cell c).row :=
  expand (fun a => (term i (c.A ∪ a.j)).hom)

private def z : Mor (Key.extra m c ⊗ₒ E) (Key.extra w.issue c) :=
  expand (fun _ => (term i c.A).hom)

private lemma xd (h : Tight k k' i) :
    x i ≫ₐ (w.issue.cell c).d = (m.cell c).d ▷ₐ E ≫ₐ y i :=
  Coupled.d (fun e k => congrArg (_ ≫ₐ ·) (h.emit e.mates.mem _ _ k))

private lemma xw (h : Tight k k' i) (a : Pair c.G) :
    x i ≫ₐ k'.watch c a =
      k.watch c a ▷ₐ E ≫ₐ (term i c.A).hom := by
  have hs := h.select a.mates.mem c.A
  unfold Key.watch
  have leg (X) (f : Mor X X) :
      (aid _ - f) ▷ₐ E = aid _ - f ▷ₐ E := by
    simpa only [AF.map_aid] using! (tRight E).map_sub (aid _) f
  erw [← Mor.seq_assoc,x, expand_proj, Mor.seq_assoc, Mor.seq_sub,Mor.seq_aid, hs,
    wr_seq, leg,Mor.seq_assoc (bipro.proj _ _ ▷ₐ E),Mor.sub_seq,Mor.aid_seq]
  rfl

private lemma xz (h : Tight k k' i) :
    x i ≫ₐ bipro.lift (k'.watch c) =
      bipro.lift (k.watch c) ▷ₐ E ≫ₐ z i := by
  apply bipro.ext_in
  intro a
  rw [Mor.seq_assoc, bipro.lift_proj, xw i h a, Mor.seq_assoc, z, expand_proj,
    ← Mor.seq_assoc, ← wr_seq, bipro.lift_proj]

private lemma rect {A B C A' B' C' : K} (s : Mor (A ⊗ₒ E) A')
    {f : Mor A B} {g : Mor A C} {f' : Mor A' B'} {g' : Mor A' C'}
    (p : Mor (B ⊗ₒ E) B') (q : Mor (C ⊗ₒ E) C')
    (l : s ≫ₐ f' = f ▷ₐ E ≫ₐ p)
    (r : s ≫ₐ g' = g ▷ₐ E ≫ₐ q) :
    s ≫ₐ bip.lift f' g' =
      (tRight E).map (bip.lift f g) ≫ₐ ((tRight E).bipIso ..).hom ≫ₐ bip.map p q := by
  apply bip.ext_in
  · rw [Mor.seq_assoc,bip.lift_fst,Mor.seq_assoc,Mor.seq_assoc,bip.map_fst,
      ← Mor.seq_assoc _ bip.fst, AF.bipIso_hom_fst, ← Mor.seq_assoc, ← AF.map_seq,
      bip.lift_fst]
    exact l
  · rw [Mor.seq_assoc,bip.lift_snd,Mor.seq_assoc,Mor.seq_assoc,bip.map_snd,
      ← Mor.seq_assoc _ bip.snd, AF.bipIso_hom_snd, ← Mor.seq_assoc, ← AF.map_seq,
      bip.lift_snd]
    exact r

theorem Tight.rect (h : Tight k k' i) :
    ∃ (u : IsoA ((m.cell c).col ⊗ₒ E) (w.issue.cell c).col)
      (v : IsoA (bip (m.cell c).row (Key.extra m c) ⊗ₒ E)
        (bip (w.issue.cell c).row (Key.extra w.issue c))),
    u.hom ≫ₐ k'.test c = k.test c ▷ₐ E ≫ₐ v.hom := by
  have x' : (x i).IsIso := expand_iso fun _ => (term i _).hom_isIso
  have y' : (y i).IsIso := expand_iso fun _ => (term i _).hom_isIso
  have z' : (z i).IsIso := expand_iso fun _ => (term i _).hom_isIso
  exact ⟨x'.iso, ((tRight E).bipIso ..).trans (bip.iso y'.iso z'.iso),
    Shear.rect _ _ _ (xd i h) (xz i h)⟩

end Shear

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
