module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt
public import OAI.NumberTheory.Langlands.WindowLemmas
public import OAI.CategoryTheory.Langlands.TensorInterchange

/-!
# Tensor-to-star comparison squares
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open scoped Ac
open Depths
variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] {d : ℝ}

abbrev swap {D : Ac} [StarTensor D] (A B E F : D) :
    IsoA ((A ⋆ₒ B) ⋆ₒ (E ⋆ₒ F)) ((A ⋆ₒ E) ⋆ₒ (B ⋆ₒ F)) :=
  @tInterchange D StarTensor.alt A B E F

structure Join (D : Ac) [Abel D] [TauDepth D] (d : ℝ) where
  back : D
  front : D
  comp : Mor back front
  killed : Killed d front

namespace Join
def winJoin (d : ℝ) (A : FB C) : Join C d where
  back := win d A
  front := win d A
  comp := aid _
  killed := killed_win ..

def mix (a b : Join C d) : Join C d where
  back := a.back ⊗ₒ b.back
  front := a.front ⋆ₒ b.front
  comp := a.comp ⊗ₐ b.comp ≫ₐ winComp d _ _
  killed := b.killed.star_left _

def Grid (a b : Join C d) (g : Mor a.back b.back) (f : Mor a.front b.front) :=
  a.comp ≫ₐ f = g ≫ₐ b.comp

variable {a b c e : Join C d}

section
omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
lemma unit (a : Join C d) : a.Grid a (aid _) (aid _) := by simp [Grid]

lemma Grid.seq {g f h k} (p : a.Grid b g f) (q : b.Grid c h k) :
    a.Grid c (g ≫ₐ h) (f ≫ₐ k) := by
  rw [Grid, ← Mor.seq_assoc, p, Mor.seq_assoc, q, Mor.seq_assoc]

lemma Grid.inv {g : IsoA a.back b.back} {f : IsoA a.front b.front}
    (p : a.Grid b g.hom f.hom) :
    b.Grid a g.inv f.inv := by
  unfold Grid
  rw [← Mor.aid_seq b.comp, ← g.inv_hom, Mor.seq_assoc g.inv, ← p, Mor.seq_assoc,
    Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

end

lemma Grid.tensor {g f h k} (p : a.Grid b g f) (q : c.Grid e h k) :
    (mix a c).Grid (mix b e) (g ⊗ₐ h) (f ⋆ₐ k) := by
  simp only [Grid, mix]
  rw [Mor.seq_assoc, winComp_nat a.killed c.killed b.killed e.killed,
    ← Mor.seq_assoc, ← tMap_seq, p, q, tMap_seq, Mor.seq_assoc]

lemma braid (a b : Join C d) :
    (mix a b).Grid (mix b a) (tBraid a.back b.back).hom (sBraid a.front b.front).hom := by
  simp only [Grid, mix]
  rw [Mor.seq_assoc, winComp_braid a.killed b.killed, ← Mor.seq_assoc,
    tBraid_nat, Mor.seq_assoc]

lemma assoc (a b c : Join C d) :
    (mix (mix a b) c).Grid (mix a (mix b c))
      (tAssoc a.back b.back c.back).hom (sAssoc a.front b.front c.front).hom := by
  suffices
      (a.comp ⊗ₐ b.comp) ⊗ₐ c.comp ≫ₐ
        winComp d _ _ ▷ₐ _ ≫ₐ winComp d _ _ ≫ₐ (sAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ a.comp ⊗ₐ b.comp ⊗ₐ c.comp ≫ₐ
        _ ◁ₐ winComp d _ _ ≫ₐ winComp d _ _ by
    rw [← Mor.seq_assoc, ← tMap_seq, Mor.seq_aid,
      ← Mor.seq_assoc (a.comp ⊗ₐ _), ← tMap_seq, Mor.seq_aid,
      ← Mor.seq_assoc] at this
    exact this
  rw [winComp_assoc a.killed b.killed c.killed,
    ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc]

lemma inter (a b c e : Join C d) :
    (mix (mix a b) (mix c e)).Grid (mix (mix a c) (mix b e))
      (tInterchange a.back b.back c.back e.back).hom (swap a.front b.front c.front e.front).hom :=
  (assoc a b _).seq <| ((unit a).tensor <|
    (assoc b c e).inv.seq <| ((braid b c).tensor (unit e)).seq (assoc c b e)).seq
    (assoc a c _).inv

variable {X Y Z : FB C}

lemma seed (d) (f : Mor Z (X ⊗ₒ Y)) :
    (winJoin d Z).Grid (mix (winJoin d X) (winJoin d Y)) ((win d).map f) (prefArrow d f) := by
  simp only [Grid, mix, winJoin, tMap_aid, Mor.aid_seq]; rfl

lemma amp (d) {X' Y' Z' E F G : FB C}
    (f : Mor Z (X ⊗ₒ Y)) (g : Mor Z' (X' ⊗ₒ Y')) (h : Mor G (E ⊗ₒ F))
    (x : Mor X' (X ⊗ₒ E)) (y : Mor Y' (Y ⊗ₒ F)) (z : Mor Z' (Z ⊗ₒ G))
    (comm : g ≫ₐ x ⊗ₐ y = z ≫ₐ f ⊗ₐ h ≫ₐ (tInterchange ..).hom) :
    prefArrow d g ≫ₐ prefArrow d x ⋆ₐ prefArrow d y =
      prefArrow d z ≫ₐ prefArrow d f ⋆ₐ prefArrow d h ≫ₐ (swap ..).hom := by
  have p := (seed d g).seq ((seed d x).tensor (seed d y))
  have q := (seed d z).seq (((seed d f).tensor (seed d h)).seq (inter ..))
  unfold Grid at p q
  erw [show (winJoin d Z').comp = aid _ from rfl, Mor.aid_seq] at p q
  erw [p, q]
  have h := congrArg (win d).map comm
  rw [AF.map_seq, AF.map_seq, AF.map_seq] at h
  exact congrArg (· ≫ₐ _) h

end Join

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
