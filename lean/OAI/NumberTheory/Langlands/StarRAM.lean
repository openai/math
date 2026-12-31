module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.Compat
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# The prefix tensor test

Dual rectangle RAM, on arrows out to the star product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands


open scoped Ac

variable {C : Ac} [Abel C] [StarTensor C] {X Y Z : C}

namespace Sb

def fence (x : Sb X) (y : Sb Y) : Sb (X ⋆ₒ Y) :=
  (x.proj ⋆ₐ y.proj).ker

lemma fence_braid (x : Sb X) (y : Sb Y) :
    (sBraid X Y).hom.pull (y.fence x) = x.fence y := by
  rw [fence, fence, ← Mor.ker_seq, ← sBraid_nat]
  exact (sBraid _ _).hom_monic.ker_seq _

variable [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [WindowTensor C]

lemma fence_eq (x : Sb X) (y : Sb Y) :
    x.fence y = (x.proj ▷ₛ Y).pull ((sLeft x.quot).sub y) := by
  rw [(WindowTensor.leftExact x.quot).sub_eq_ker_proj]
  change _ = Mor.pull _ (x.quot ◁ₛ y.proj).ker
  rw [← Mor.ker_seq, ← sMap_seq, Mor.seq_aid, Mor.aid_seq]
  rfl

lemma fence_top (x : Sb X) : x.fence (⊤ : Sb Y) = ⊤ := by
  rw [fence_eq, AF.sub_top, Mor.pull_top]

lemma top_fence (y : Sb Y) : (⊤ : Sb X).fence y = ⊤ := by
  rw [← fence_braid, fence_top, Mor.pull_top]

lemma fence_inf (x : Sb X) (y y' : Sb Y) :
    x.fence (y ⊓ y') = x.fence y ⊓ x.fence y' := by
  simp only [fence_eq, (WindowTensor.leftExact _).sub_inf, Mor.pull_inf]

lemma inf_fence (x x' : Sb X) (y : Sb Y) :
    (x ⊓ x').fence y = x.fence y ⊓ x'.fence y := by
  rw [← fence_braid, fence_inf, Mor.pull_inf, fence_braid, fence_braid]

lemma fence_mono {x x' : Sb X} {y y' : Sb Y} (hx : x ≤ x') (hy : y ≤ y') :
    x.fence y ≤ x'.fence y' := by
  rw [← inf_eq_left.mpr hx, ← inf_eq_left.mpr hy, fence_inf, inf_fence _ _ y']
  exact inf_le_right.trans inf_le_right

lemma fence_pull_right (g : Mor Y Z) (x : Sb X) (z : Sb Z) :
    (X ◁ₛ g).pull (x.fence z) = x.fence (g.pull z) := by
  rw [fence_eq, fence_eq, (WindowTensor.leftExact x.quot).sub_pull]
  show _ = (x.proj ▷ₛ Y).pull ((x.quot ◁ₛ g).pull _)
  rw [← Mor.seq_pull, ← Mor.seq_pull, ← sMap_seq, ← sMap_seq]
  simp

lemma fence_pull_left (f : Mor X Z) (z : Sb Z) (y : Sb Y) :
    (f ▷ₛ Y).pull (z.fence y) = (f.pull z).fence y := by
  rw [← fence_braid, ← Mor.seq_pull, sBraid_nat, Mor.seq_pull, fence_pull_right, fence_braid]

lemma fence_pull {W : C} (f : Mor X Z) (g : Mor Y W) (z : Sb Z) (w : Sb W) :
    (f ⋆ₐ g).pull (z.fence w) = (f.pull z).fence (g.pull w) := by
  rw [← fence_pull_left, ← fence_pull_right, ← Mor.seq_pull, ← sMap_seq,
    Mor.seq_aid, Mor.aid_seq]

end Sb

variable [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [WindowTensor C]

namespace Mor

variable (f : Mor Z (X ⋆ₒ Y))

def staram : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ where
  rel x y z := (OrderDual.ofDual z ≤ f.pull (Sb.fence x y))
  mono hr hx hy hz := le_trans hz (hr.trans (pull_mono _ (Sb.fence_mono hx hy)))
  bot_left _ _ := by change _ ≤ f.pull (Sb.fence ⊤ _); erw [Sb.top_fence, pull_top]; exact le_top
  bot_right _ _ := by change _ ≤ f.pull (Sb.fence _ ⊤); erw [Sb.fence_top, pull_top]; exact le_top
  top _ _ := bot_le
  sup_left h h' := (le_inf h h').trans_eq ((pull_inf ..).symm.trans (congrArg _ (Sb.inf_fence ..).symm))
  sup_right h h' := (le_inf h h').trans_eq ((pull_inf ..).symm.trans (congrArg _ (Sb.fence_inf ..).symm))
  inf h h' := sup_le h h'

lemma staram_rel (x : Sb X) (y : Sb Y) (z : Sb Z) :
    f.staram.rel x y z ↔ z ≤ f.pull (x.fence y) := Iff.rfl

lemma staram_zero (x : Sb X) (y : Sb Y) (z : Sb Z) :
    f.staram.rel x y z ↔ z.incl ≫ₐ f ≫ₐ x.proj ⋆ₐ y.proj = 0 := by
  rw [staram_rel, Sb.fence, ← ker_seq, le_ker_iff]

lemma staram_compat {X' Y' Z' : C} (g : Mor Z' (X' ⋆ₒ Y'))
    {x : Mor X X'} {y : Mor Y Y'} {z : Mor Z Z'}
    (h : f ≫ₐ x ⋆ₐ y = z ≫ₐ g) :
    g.staram.Compat f.staram x.pull y.pull z.push := by
  intro a b c
  erw [staram_rel, staram_rel, push_le_iff, ← Sb.fence_pull, ← seq_pull, h, seq_pull]

lemma staram_braid (x : Sb X) (y : Sb Y) (z : Sb Z) :
    (f ≫ₐ (sBraid X Y).hom).staram.rel y x z ↔ f.staram.rel x y z := by
  rw [staram_rel, staram_rel, seq_pull, Sb.fence_braid]

lemma staram_tau_right (x : Sb X) (y : Sb Y) (z : Sb Z) (t : ℝ) :
    f.staram.rel x ((tau t Y).pull y) z ↔ f.staram.rel x y ((tau t Z).push z) := by
  rw [staram_rel, staram_rel, push_le_iff, ← Sb.fence_pull_right, ← WindowTensor.tau_star,
    ← seq_pull, ← seq_pull, tau_nat]

lemma staram_tau_left (x : Sb X) (y : Sb Y) (z : Sb Z) (t : ℝ) :
    f.staram.rel ((tau t X).pull x) y z ↔ f.staram.rel x y ((tau t Z).push z) := by
  rw [← staram_braid, staram_tau_right, staram_braid]

end Mor

end OAI.NumberTheory.Langlands
