module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSnapshot
public import OAI.NumberTheory.Langlands.TrimRAM

/-!
# Splits of snapshots: rectangle tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {C₁ C₂ C₃ : Ac}
  [Abel C₁] [Abel C₂] [Abel C₃] {X : C₁} {Y : C₂} {Z : C₃}
  {a : Shutter X} {b : Shutter Y} {c : Shutter Z}

structure SnapSplit (a : Shutter X) (b : Shutter Y) (c : Shutter Z) where
  ram : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ
  balanced (t : ℝ) : ram.Balanced (a.op t).pull (b.op t).pull (c.op t).push

namespace SnapSplit

variable (s : SnapSplit a b c)

abbrev Test (x : Sb X) (y : Sb Y) (z : Sb Z) : Prop :=
  s.ram.rel x y z

lemma balance {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (x y z) :
    s.Test ((a.op t).pull x) ((b.op u).pull y) z ↔
    s.Test x y ((c.op (t+u)).push z) := by
  unfold Test
  erw [(s.balanced u).right, (s.balanced t).left, c.add ht hu, Mor.seq_push]

lemma test_push {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x y z} (h : s.Test x y z) :
    s.Test ((a.op t).push x) ((b.op u).push y) ((c.op (t+u)).push z) := by
  rw [← s.balance ht hu]
  exact s.ram.mono h ((a.op t).gc.le_u_l x) ((b.op u).gc.le_u_l y) le_rfl

lemma cross {x x' y y' z} (hl : s.Test x y' z) (hr : s.Test x' y z)
    (h : s.Test x y z) (h' : s.Test x' y' z) :
    s.Test (x ⊓ x') (y ⊓ y') z :=
  s.ram.sup_left (s.ram.sup_right h hl) (s.ram.sup_right hr h')

lemma clip {x x' y y' z} (hl : s.Test x' ⊥ z) (hr : s.Test ⊥ y' z) (h : s.Test x y z) :
    s.Test (x ⊓ x') (y ⊓ y') z :=
  s.ram.sup_left (s.ram.sup_right h (s.ram.left hr le_top)) (s.ram.right hl le_top)

lemma ker_left (t) : s.Test (a.op t).ker ⊥ (c.op t).ker := by
  unfold Test
  erw [← Mor.pull_bot, (s.balanced t).left, Mor.push_ker]
  exact s.ram.top ..

lemma ker_right (t) : s.Test ⊥ (b.op t).ker (c.op t).ker := by
  unfold Test
  erw [← Mor.pull_bot, (s.balanced t).right, Mor.push_ker]
  exact s.ram.top ..

variable [EMeasured C₁] [EMeasured C₂] [EMeasured C₃]

def Sees (x : Snapshot a) (y : Snapshot b) (z : Snapshot c) : Prop :=
  s.Test x.val y.val z.val

lemma sees_mono {x x' y y' z z'} (h : s.Sees x y z)
    (hx : x ≤ x') (hy : y ≤ y') (hz : z' ≤ z) : s.Sees x' y' z' :=
  s.ram.mono h hx hy hz

lemma sees_lower {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {x y z} (h : s.Sees x y z) :
    s.Sees (lower t x) (lower u y) (lower (t+u) z) :=
  s.test_push ht hu h

lemma sees_film {x y z} (h : s.Sees x y z) (t) :
    s.Sees (x.film t) (y.film t) (z.film t) :=
  s.clip (s.ram.out (s.ker_left t) (show (z.film t).val ≤ _ from inf_le_right))
    (s.ram.out (s.ker_right t) (show (z.film t).val ≤ _ from inf_le_right))
    (s.ram.out h (show (z.film t).val ≤ _ from inf_le_left))

/-- Approximate tests can be made exact in our localized categories. -/
def Closed : Prop :=
  ∀ x y z, (∀ ε : ℝ, 0 < ε → ∃ x' y' z',
    s.Sees x' y' z' ∧ gap x' x ≤ ε ∧ gap y' y ≤ ε ∧ gap z z' ≤ ε) → s.Sees x y z

end SnapSplit

end OAI.NumberTheory.Langlands.LatticeModifications
