module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.TailTensorBasic
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Diamond: the win-comparison image

Used for packet and Cartesian box products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {X Y Z M N : C}

/-- Diamond on two cuts killed at width h (junk otherwise). -/
def diamond (h : ℝ) (x : Sb X) (y : Sb Y) : Sb (X ⋆ₒ Y) :=
  (winComp h x.obj y.obj ≫ₐ x.incl ⋆ₐ y.incl).range

variable {h : ℝ}

/-- Range version using arbitrary presentations (not necessarily subobjects). -/
lemma diamond_range (hm : Killed h M) (hn : Killed h N) (f : Mor M X) (g : Mor N Y) :
    diamond h f.range g.range = (winComp h M N ≫ₐ f ⋆ₐ g).range := by
  let i := f.factor
  let j := g.factor
  have hi : i.Epic := f.factor_epic
  have hj : j.Epic := g.factor_epic
  have f' : i ≫ₐ f.range.incl = f := f.factor_incl
  have g' : j ≫ₐ g.range.incl = g := g.factor_incl
  rw [diamond, ← (hi.tensor hj).range_seq, ← Mor.seq_assoc,
    ← winComp_nat hm hn (hm.epic hi) (hn.epic hj), Mor.seq_assoc,
    ← sMap_seq, f', g']

lemma diamond_push (f : Mor X M) (g : Mor Y N) {x : Sb X} {y : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    (f ⋆ₐ g).push (diamond h x y) = diamond h (f.push x) (g.push y) := by
  have hf : (x.incl ≫ₐ f).range = f.push x := by rw [Mor.range_seq, Sb.range_incl]
  have hg : (y.incl ≫ₐ g).range = g.push y := by rw [Mor.range_seq, Sb.range_incl]
  rw [← hf, ← hg, diamond_range hx hy, diamond, sMap_seq,
    ← Mor.seq_assoc, Mor.range_seq _ (f ⋆ₐ g)]

lemma diamond_eq (hx : Killed h X) (hy : Killed h Y) (x : Sb X) (y : Sb Y) :
    diamond h x y = (winComp h X Y).push (x.tensor y) := by
  rw [diamond, winComp_nat (hx.monic x.incl_monic) (hy.monic y.incl_monic) hx hy,
    Mor.range_seq]
  rfl

lemma diamond_braid (x : Sb X) (y : Sb Y)
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    (sBraid X Y).hom.push (diamond h x y) = diamond h y x := by
  rw [diamond, ← Mor.range_seq, Mor.seq_assoc, sBraid_nat, ← Mor.seq_assoc,
    winComp_braid hx hy, Mor.seq_assoc, (tBraid _ _).hom_epic.range_seq]
  rfl

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_iff {x : Sb X} : Killed h x.obj ↔ x ≤ K h X := by
  rw [killed_iff, ← pull_K h x.incl_monic, ← top_le_iff, ← Mor.push_le_iff,
    Mor.push_top, Sb.range_incl]

lemma diamond_formula {x : Sb X} {y : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    diamond h x y =
      (winComp h _ _ ≫ₐ (K h X).incl ⋆ₐ (K h Y).incl).push
        (((K h X).incl.pull x).tensor ((K h Y).incl.pull y)) := by
  rw [Mor.seq_push, ← diamond_eq (killed_K ..) (killed_K ..),
    diamond_push _ _ ((killed_K ..).sub _) ((killed_K ..).sub _),
    Mor.push_pull, Mor.push_pull, Sb.range_incl, Sb.range_incl,
    inf_eq_left.mpr (killed_cut_iff.mp hx), inf_eq_left.mpr (killed_cut_iff.mp hy)]

variable {x x' : Sb X} {y y' : Sb Y}

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_mono (hx : Killed h x'.obj) (hxx : x ≤ x') : Killed h x.obj :=
  killed_cut_iff.mpr (hxx.trans (killed_cut_iff.mp hx))

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_sup (hx : Killed h x.obj) (hx' : Killed h x'.obj) :
    Killed h (x ⊔ x').obj :=
  killed_cut_iff.mpr (sup_le (killed_cut_iff.mp hx) (killed_cut_iff.mp hx'))

lemma diamond_mono (hx : Killed h x'.obj) (hy : Killed h y'.obj)
    (hxx : x ≤ x') (hyy : y ≤ y') :
    diamond h x y ≤ diamond h x' y' := by
  rw [diamond_formula hx hy, diamond_formula (killed_cut_mono hx hxx)
    (killed_cut_mono hy hyy)]
  exact Mor.push_mono _ (Sb.tensor_mono (Mor.pull_mono _ hxx) (Mor.pull_mono _ hyy))

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
private lemma pull_ksup (hx : Killed h x.obj) (hx' : Killed h x'.obj) :
    (K h X).incl.pull (x ⊔ x') = (K h X).incl.pull x ⊔ (K h X).incl.pull x' := by
  rw [← (K h X).incl_monic.pull_push ((K h X).incl.pull x ⊔ _),
    Mor.push_sup, Mor.push_pull, Mor.push_pull, Sb.range_incl,
    inf_eq_left.mpr (killed_cut_iff.mp hx), inf_eq_left.mpr (killed_cut_iff.mp hx')]

lemma diamond_sup_left (hx : Killed h x.obj) (hx' : Killed h x'.obj)
    (hy : Killed h y.obj) :
    diamond h (x ⊔ x') y = diamond h x y ⊔ diamond h x' y := by
  rw [diamond_formula hx hy, diamond_formula hx' hy, diamond_formula (killed_cut_sup hx hx') hy,
    pull_ksup hx hx', Sb.sup_tensor, Mor.push_sup]

lemma diamond_sup_right (hx : Killed h x.obj) (hy : Killed h y.obj)
    (hy' : Killed h y'.obj) :
    diamond h x (y ⊔ y') = diamond h x y ⊔ diamond h x y' := by
  rw [diamond_formula hx hy, diamond_formula hx hy', diamond_formula hx (killed_cut_sup hy hy'),
    pull_ksup hy hy', Sb.tensor_sup, Mor.push_sup]

lemma killed_diamond (hx : Killed h x.obj) (y : Sb Y) :
    Killed h (diamond h x y).obj :=
  (hx.tensor_right _).epic (Mor.factor_epic _)

lemma diamond_tau (hx : Killed h x.obj) (hy : Killed h y.obj) (t : ℝ) :
    (tau t _).push (diamond h x y) = diamond h x ((tau t _).push y) := by
  rw [tau_star, diamond_push _ _ hx hy, Mor.aid_push]

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_push (hx : Killed h x.obj) (f : Mor X Y) : Killed h (f.push x).obj := by
  rw [killed_cut_iff, Mor.push_le_iff]
  exact (killed_cut_iff.mp hx).trans (le_pull_K h f)

variable {t : ℝ}

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
private lemma tau_image (y : Sb Y) (t) :
    ((tau t y.obj).range.incl ≫ₐ y.incl).range = (tau t Y).push y := by
  rw [Mor.range_seq, Sb.range_incl, ← Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl]

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] in
lemma killed_cut_tau (hh : 0 ≤ h) (ht : 0 ≤ t) (hy : Killed (h+t) y.obj) :
    Killed h ((tau t _).push y).obj := by
  rw [← tau_image]
  have e : Killed h (tau t y.obj).range.obj := by
    rw [tau_range]
    exact (killed_add_D hh ht).mp hy
  exact e.epic (Mor.factor_epic _)

lemma diamond_subdivide (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hx : Killed h x.obj) (hy : Killed (h+t) y.obj) :
    diamond (h+t) x y = diamond h x ((tau t _).push y) := by
  have e : Killed h (tau t y.obj).range.obj := by
    rw [tau_range]
    exact (killed_add_D hh ht).mp hy
  have cell := winComp_subdivide (le_add_of_nonneg_right ht) hx hy e
    (tau t y.obj).factor_epic (tau t y.obj).range.incl_monic
    (by rw [Mor.factor_incl, add_sub_cancel_left])
  have he := diamond_range hx e x.incl ((tau t y.obj).range.incl ≫ₐ y.incl)
  rw [tau_image, Sb.range_incl] at he
  rw [he, diamond, ← cell, Mor.seq_assoc,
    ((show (aid x.obj).Epic from fun a => ⟨a, by simp⟩).tensor (tau t y.obj).factor_epic).range_seq,
    Mor.seq_assoc, ← sMap_seq, Mor.aid_seq]

lemma diamond_subdivide_left (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hx : Killed (h+t) x.obj) (hy : Killed h y.obj) :
    diamond (h+t) x y = diamond h ((tau t _).push x) y := by
  rw [← diamond_braid _ _ (hy.mono (le_add_of_nonneg_right ht)) hx,
    diamond_subdivide hh ht hy hx, diamond_braid _ _ hy (killed_cut_tau hh ht hx)]

lemma diamond_lower (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hx : Killed (h+t) x.obj) (hy : Killed (h+t) y.obj) :
    (tau t _).push (diamond (h+t) x y) = diamond h ((tau t _).push x) ((tau t _).push y) := by
  rw [diamond_tau hx hy, diamond_subdivide_left hh ht hx (killed_cut_tau hh ht hy)]

lemma killed_star (X : C) (hy : Killed h Y) : Killed h (X ⋆ₒ Y) := by
  rw [killed_iff_tau, tau_star, killed_iff_tau.mp hy]
  exact (sLeft X).map_zero Y Y

lemma diamond_assoc {z : Sb Z}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (hz : Killed h z.obj) :
    (sAssoc X Y Z).hom.push (diamond h (diamond h x y) z) =
      diamond h x (diamond h y z) := by
  have left := diamond_range (hx.tensor_right y.obj) hz
    (winComp h x.obj y.obj ≫ₐ x.incl ⋆ₐ y.incl) z.incl
  have right := diamond_range hx (hy.tensor_right z.obj) x.incl
    (winComp h y.obj z.obj ≫ₐ y.incl ⋆ₐ z.incl)
  rw [Sb.range_incl] at left right
  change diamond h (diamond h x y) z = _ at left
  change diamond h x (diamond h y z) = _ at right
  rw [left, right, ← Mor.range_seq]
  rw [show (winComp h _ _ ≫ₐ x.incl ⋆ₐ y.incl) ⋆ₐ z.incl =
    winComp h x.obj y.obj ▷ₛ z.obj ≫ₐ (x.incl ⋆ₐ y.incl) ⋆ₐ z.incl by
      rw [← sMap_seq, Mor.aid_seq],
    show x.incl ⋆ₐ (winComp h _ _ ≫ₐ y.incl ⋆ₐ z.incl) =
    x.obj ◁ₛ winComp h y.obj z.obj ≫ₐ x.incl ⋆ₐ y.incl ⋆ₐ z.incl by
      rw [← sMap_seq, Mor.aid_seq]]
  rw [← Mor.seq_assoc (winComp h (x.obj ⊗ₒ y.obj) _),
    winComp_nat (hx.tensor_right _) hz (killed_star _ hy) hz,
    ← Mor.seq_assoc (winComp h _ (y.obj ⊗ₒ z.obj)),
    winComp_nat hx (hy.tensor_right _) hx (killed_star _ hz)]
  rw [Mor.seq_assoc, sAssoc_nat, ← Mor.seq_assoc, Mor.seq_assoc (_ ▷ₐ _),
    winComp_assoc hx hy hz, Mor.seq_assoc (tAssoc ..).hom,
    (tAssoc ..).hom_epic.range_seq]

end OAI.NumberTheory.Langlands.LatticeModifications
