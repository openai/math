module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam

/-!
# Splitting screens

A finite family of projections (beams) identifying a screen with a
weighted direct product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static} {ι : Type*} [Fintype ι]

structure Split (X : Screen S) (Y : ι → Screen S) (p : ∀ i, Beam X (Y i))
    (wt : ι → ℝ) : Prop where
  nonneg (i) : 0 ≤ wt i
  pos (i) : (Y i).rank = 1 → 0 < wt i
  rk_eq {A} (x : X.Cut A) : rk x = ∑ i, wt i * rk ((p i).cut x)
  exact (i) : (p i).Exact
  onto {A} (x : ∀ i, (Y i).Cut A) : ∃ a, ∀ i, (p i).cut a = x i

namespace Split

variable {X : Screen S} {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {wt : ι → ℝ}
  (s : Split X Y p wt) {A B : Alphabet}

include s

theorem rank_eq : X.rank = ∑ i, wt i * (Y i).rank := by
  simpa using s.rk_eq (⊤ : X.Cut finiteKit.unit)

theorem le_iff {x y : X.Cut A} :
    x ≤ y ↔ ∀ i, (p i).cut x ≤ (p i).cut y := by
  refine ⟨fun h i => (p i).monotone h, fun h => ?_⟩
  apply inf_eq_left.mp
  apply eq_of_le_of_rk_ge inf_le_left
  rw [s.rk_eq x, s.rk_eq (x ⊓ y)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [(s.exact i).inf, inf_eq_left.mpr (h i)]

theorem inj {x y : X.Cut A} (h : ∀ i, (p i).cut x = (p i).cut y) : x = y :=
  le_antisymm (s.le_iff.mpr fun i => (h i).le) (s.le_iff.mpr fun i => (h i).ge)

/-- Assemble cuts by panes. -/
def fuse (x : ∀ i, (Y i).Cut A) : X.Cut A := (s.onto x).choose

@[simp] theorem cut_fuse (x : ∀ i, (Y i).Cut A) (i : ι) :
    (p i).cut (s.fuse x) = x i :=
  (s.onto x).choose_spec i

@[simp] theorem fuse_cut (x : X.Cut A) : s.fuse (fun i => (p i).cut x) = x :=
  s.inj fun _ => s.cut_fuse ..

/-- As an order isomorphism. -/
def iso (A : Alphabet) : X.Cut A ≃o (∀ i, (Y i).Cut A) where
  toFun x i := (p i).cut x
  invFun := s.fuse
  left_inv := s.fuse_cut
  right_inv x := funext (s.cut_fuse x)
  map_rel_iff' := s.le_iff.symm

theorem push_fuse (x : ∀ i, (Y i).Cut A) (f : Port A B) :
    X.push f (s.fuse x) = s.fuse (fun i => (Y i).push f (x i)) := by
  apply s.inj
  intro i
  rw [Beam.cut_push, cut_fuse, cut_fuse]

end Split

end OAI.NumberTheory.Langlands.GaloisReciprocity
