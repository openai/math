module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
import OAI.Combinatorics.Langlands.Pi
import OAI.NumberTheory.Langlands.Weight.RankedWeight

/-!
# Weighted product screens

Existence of a splitting with prescribed factors and weights
(`Split.exists_product`); beams into a split screen.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Split

open Combinatorics.Langlands

variable {S : Static} {ι : Type} [Fintype ι]

section Product

variable (Y : ι → Screen S) (w : ι → PosReal)

private def avg : ℝ := ∑ i, (w i : ℝ) * (Y i).rank

private abbrev Pieces (A : Alphabet) := ∀ i, Weight (w i) ((Y i).Cut A)

private lemma rk_pieces {A : Alphabet} (x : Pieces Y w A) :
    rk x = ∑ i, (w i : ℝ) * rk (x i).val :=
  rk_pi _

@[instance_reducible]
private def model (h : avg Y w = 0 ∨ avg Y w = 1) : Screen S where
  rank := avg Y w
  rank_spec := h
  Cut := Pieces Y w
  rk_top A := by simp only [rk_pieces, Pi.top_apply, Weight.val_top, Rack.rk_top, avg]
  push f x i := ⟨(Y i).push f (x i).val⟩
  push_refl _ := funext fun i => Weight.ext ((Y i).push_refl _)
  push_trans f g _ := funext fun i => Weight.ext ((Y i).push_trans f g _)
  rk_push _ _ := by simp only [rk_pieces, Rack.rk_push]
  push_top f := funext fun i => Weight.ext ((Y i).push_top f)
  push_bot f := funext fun i => Weight.ext ((Y i).push_bot f)
  push_inf _ _ _ := funext fun i => Weight.ext ((Y i).push_inf _ _ _)
  push_sup _ _ _ := funext fun i => Weight.ext ((Y i).push_sup _ _ _)
  st x i := ⟨(Y i).st x⟩
  rk_st _ := by simp only [rk_pieces, Screen.rk_st, avg, Finset.sum_mul, mul_assoc]
  st_top := funext fun i => Weight.ext (Y i).st_top
  st_bot := funext fun i => Weight.ext (Y i).st_bot
  st_inf _ _ := funext fun i => Weight.ext ((Y i).st_inf _ _)
  st_sup _ _ := funext fun i => Weight.ext ((Y i).st_sup _ _)
  st_push _ _ := funext fun i => Weight.ext ((Y i).st_push _ _)
  indep h _ _ := by
    simp only [rk_pieces, Pi.inf_apply, Weight.val_inf, Screen.indep _ h, Finset.sum_mul, mul_assoc]

private lemma bound (A : Alphabet) (i : ι) :
    RankBound (fun x : Pieces Y w A => (x i).val) (w i : ℝ)⁻¹ := by
  intro x y h
  rw [le_inv_mul_iff₀ (w i).property, rk_pieces Y w x, rk_pieces Y w y,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (w j).property.le
      (sub_nonneg.mpr (rk_mono (Weight.val_le.mpr (h j)))))
    (Finset.mem_univ i)

private def proj (h : avg Y w = 0 ∨ avg Y w = 1) (i : ι) :
    Beam (model Y w h) (Y i) where
  cut x := (x i).val
  monotone := fun h => h i
  bound A := ⟨_, inv_nonneg.mpr (w i).property.le, bound Y w A i⟩
  cut_push _ _ := rfl
  cut_st _ := rfl
  cut_box _ _ _ := rfl
  cut_hull _ _ _ := rfl

end Product

@[expose] public section

/-- Realize any admissible mixture of screens. Weights can vanish on empty panes. -/
theorem exists_product (Y : ι → Screen S) (wt : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ wt i) (pos : ∀ i, (Y i).rank = 1 → 0 < wt i)
    (hs : (∑ i, wt i * (Y i).rank) = 0 ∨ (∑ i, wt i * (Y i).rank) = 1) :
    ∃ (X : Screen S) (p : ∀ i, Beam X (Y i)), Split X Y p wt := by
  let w (i : ι) : PosReal := if h : 0 < wt i then ⟨wt i, h⟩ else 1
  have he (i : ι) : (Y i).rank = 1 → (w i : ℝ) = wt i := by
    intro h
    exact congrArg Subtype.val (dite_eq_left (pos i h))
  have ha : avg Y w = ∑ i, wt i * (Y i).rank := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (Y i).rank_spec with h|h
    · rw [h, mul_zero, mul_zero]
    · rw [he i h]
  rw [← ha] at hs
  refine ⟨model Y w hs, proj Y w hs, ⟨nonneg, pos, ?_, ?_, ?_⟩⟩
  · intro A x
    refine (rk_pieces Y w x).trans (Finset.sum_congr rfl fun i _ => ?_)
    change (w i : ℝ) * rk (x i).val = wt i * rk (x i).val
    rcases (Y i).rank_spec with h|h
    · rw [(Y i).trivial_cut h (x i).val, Rack.rk_top, h, mul_zero, mul_zero]
    · rw [he i h]
  · intro i A
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro A x
    exact ⟨fun i => ⟨x i⟩, fun _ => rfl⟩

variable {X : Screen S} {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)}
    {wt : ι → ℝ} (s : Split X Y p wt) {Z : Screen S} (f : ∀ i, Beam Z (Y i))
    {A : Alphabet}

/-- Combine beams into a split screen. -/
def lift : Beam Z X where
  cut x := s.fuse fun i => (f i).cut x
  monotone := by
    intro A x y h
    apply s.le_iff.mpr
    intro i
    rw [s.cut_fuse, s.cut_fuse]
    exact (f i).monotone h
  bound A := by
    choose c hc hb using fun i => (f i).bound A
    refine ⟨∑ i, wt i * c i, Finset.sum_nonneg
      (fun i _ => mul_nonneg (s.nonneg i) (hc i)), ?_⟩
    intro x y h
    rw [s.rk_eq, s.rk_eq (s.fuse fun i => (f i).cut x),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [s.cut_fuse, s.cut_fuse, ← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i h) (s.nonneg i)
  cut_push g x := by
    apply s.inj
    intro i
    rw [Beam.cut_push, s.cut_fuse, s.cut_fuse, Beam.cut_push]
  cut_st d := by
    apply s.inj
    intro i
    rw [s.cut_fuse, Beam.cut_st, Beam.cut_st]
  cut_box h x d := by
    apply s.inj
    intro i
    rw [Beam.cut_box _ h, s.cut_fuse, s.cut_fuse, Beam.cut_box _ h]
  cut_hull h x d := by
    apply s.inj
    intro i
    rw [Beam.cut_hull _ h, s.cut_fuse, s.cut_fuse, Beam.cut_hull _ h]

@[simp] theorem cut_lift (i : ι) (x : Z.Cut A) :
    (p i).cut ((s.lift f).cut x) = (f i).cut x :=
  s.cut_fuse ..

@[simp] theorem flag_lift (i : ι) (x : Z.Flag A) :
    (p i).flag ((s.lift f).flag x) = (f i).flag x :=
  Score2.ext <| funext fun _ => s.cut_lift ..

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Split
