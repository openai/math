module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.GD.Temple
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven

/-!
# Warmth of reels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint Filter

variable {R : Roster} {S : Shape R}

def Shape.Bright (S : Shape R) (l : ℕ) : Prop :=
  0 < l ∧ ∀ ⦃O : Layer S⦄, O.Valid → l ≤ O.level → O.Gilded

lemma Shape.Bright.mono {l m : ℕ} (h : S.Bright l) (e : l ≤ m) : S.Bright m :=
  ⟨h.1.trans_le e,fun _ w d => h.2 w (e.trans d)⟩

lemma Shape.eventually_bright (S : Shape R) [CrownAPI S] : ∀ᶠ l in atTop, S.Bright l :=
  (eventually_gt_atTop 0).and CrownAPI.eventually_gilded

variable [ReelBase R] {a : ℕ}

class TempleReel (R : Roster) [ReelBase R] : Prop where
  step [Subsingleton R.I] {S : Shape R} {a : ℕ} (i : R.I) {l : ℕ}
      (hl : S.Bright l) (α : Type) [Finite α] (x : Years S a l) :
    ∀ᶠ y : Years S a l in atTop, ∃ e : x ≤ y,
      ((y.2.1.node i α).capIncl.trans ((S.reel i a l α).step e).map).Temple

class ReelWarm (R : Roster) [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] :
    Prop where
  shape [Subsingleton R.I] {S : Shape R} (i : R.I) (a : ℕ) {l : ℕ}
      (hl : S.Bright l) (α : Type) [Finite α] :
    (S.reel i a l α).Warm
  lug [Subsingleton R.I] {S : Shape R} {m : ℕ} {Z : Lug S m} (h : Z.Adornment)
      (i : R.I) (a : ℕ) {l : ℕ} (hl : S.Bright l) (le : m ≤ l)
      (α : Type) [Finite α] :
    (Z.reel i a le α).Warm
  rim [Subsingleton R.I] {S : Shape R} {m : ℕ} {T : Trait S}
      {M : Model (Layer.plain S m) T} (D : Drape M)
      (hc : Charted M.special.space) (i : R.I) (a : ℕ) {l : ℕ}
      (hl : S.Bright l) (le : m ≤ l) (α : Type) [Finite α] :
    (M.lug.reel i a le α).Rim (fun y => D.seam y.2.1 i (le.trans y.2.2) α)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
