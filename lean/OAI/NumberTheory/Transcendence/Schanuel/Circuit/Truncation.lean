module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Swapping truncated states

In nested positions `H → x → L` (meaning that the corresponding
shears are free), the tails of either adjacent step are controlled
by those of the total. Proved also with displacement errors.
This only requires circuit algebra and the fee axioms, in particular
dilution.
In an arena with a buffer, a point between caps can thus compare
to anchors with concrete estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

namespace Circuit

variable {R : Type*} [GateSystem R] {V : R → Type*} [Wires V]
    [∀ A, MetricSpace (V A)] [∀ A, Space (V A)] [∀ A, Tail (V A)]
    [IsometricGates V] [Nice V] [MassTail V] {A : R}

/-- If three shears give a swap (on at least one register), displacement
tails control the pair. More precisely, paying distance for outer shears
leaves just the fee for one reverse displacement. -/
lemma tailNorm_swap (g : A ◇ A ⇝ A ◇ A) (x y : V A)
    (hswap : ∃ z : V A,
      run (g ⨟ swapG ⨟ invG g ⨟ invG swapG ⨟ g) (x ⊠ y) = y ⊠ z)
    (s : ℝ) :
    tailNorm x y s ≤
      2 * dist (run g (x ⊠ y)) (x ⊠ y) +
      tailNorm (run g (y ⊠ x)) (y ⊠ x) s := by
  obtain ⟨z,h⟩ := hswap
  apply (tailNorm_pack_lower_right x y y z s).trans
  rw [← h]
  rw [run_seq]
  apply (tailNorm_triangle_right _ (run (swapG ⨟ invG g ⨟ invG swapG ⨟ g) (x ⊠ y)) _ _).trans
  rw [dist_run]
  simp only [run_seq, run_swap]
  have core : tailNorm (x ⊠ y) (run (invG swapG) (run (invG g) (y ⊠ x))) s =
      tailNorm (run g (y ⊠ x)) (y ⊠ x) s := by
    rw [← tailNorm_run swapG, run_inv', run_swap, ← tailNorm_run g, run_inv']
  rw [two_mul, add_right_comm, ← core, dist_comm (run g (x ⊠ y))]
  exact add_le_add_left (by
    simpa only [tailNorm_run] using
      tailNorm_triangle_left (x ⊠ y) (run g (x ⊠ y))
        (run g (run (invG swapG) (run (invG g) (y ⊠ x)))) s) _

omit [IsometricGates V] [Nice V] in
lemma tailNorm_run_bridge
    (d : A ⇝ A) (a b : V A) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm (run d a) a (2*s) ≤ 2*tailNorm a b s + dist (run d b) b := by
  rw [two_mul s]
  refine (tailNorm_triangle _ (run d b) _ hs hs).trans ?_
  rw [tailNorm_run, tailNorm_comm a b]
  linarith only [tailNorm_triangle_left (run d b) b a s]

lemma tailNorm_nested_lower (g : A ◇ A ⇝ A ◇ A) (hi x lo : V A)
    (hswap : ∃ z : V A,
      run (g ⨟ swapG ⨟ invG g ⨟ invG swapG ⨟ g) (x ⊠ lo) = lo ⊠ z)
    {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x lo (2*s) ≤ 2*tailNorm hi lo s +
      (dist (run g (hi ⊠ x)) (hi ⊠ x) + 2*dist (run g (x ⊠ lo)) (x ⊠ lo)) := by
  have h := tailNorm_run_bridge g (lo ⊠ x) (hi ⊠ x) hs
  rw [tailNorm_pack_right, tailNorm_comm lo hi] at h
  linarith only [h, tailNorm_swap g x lo hswap (2*s)]

lemma tailNorm_nested_upper (g : A ◇ A ⇝ A ◇ A) (hi x lo : V A)
    (hswap : ∃ z : V A,
      run (g ⨟ swapG ⨟ invG g ⨟ invG swapG ⨟ g) (hi ⊠ x) = x ⊠ z)
    {s : ℝ} (hs : 0 ≤ s) :
    tailNorm hi x (2*s) ≤ 2*tailNorm hi lo s +
      (2*dist (run g (hi ⊠ x)) (hi ⊠ x) + dist (run g (x ⊠ lo)) (x ⊠ lo)) := by
  have h := tailNorm_run_bridge g (x ⊠ hi) (x ⊠ lo) hs
  rw [tailNorm_pack_left] at h
  linarith only [h, tailNorm_swap g hi x hswap (2*s)]

end Circuit

open Circuit

/-- Signed swap by three shears. -/
lemma tailNorm_swapGate (X : Type) [AddCommGroup X] :
    let g : X ◇ X ⇝ X ◇ X := shear id
    (g ⨟ swapG ⨟ invG g ⨟ invG swapG ⨟ g) = swapG ⨟ idG ⨷ (Equiv.neg X) := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  change (x + (y-x), y-x-(x+(y-x))) = (y,-x)
  congr 1 <;> abel

lemma tailNorm_swapWitness {S : Type → Type*} [Wires S] {X : Type} [AddCommGroup X] (x y : S X) :
    let g : X ◇ X ⇝ X ◇ X := shear id
    ∃ z, run (g ⨟ swapG ⨟ invG g ⨟ invG swapG ⨟ g) (x ⊠ y) = y ⊠ z := by
  dsimp only
  rw [tailNorm_swapGate, run_seq, run_swap, run_par, run_id]
  exact ⟨_, rfl⟩

namespace StateSpace

variable {A : StateSpace} [A.Buffered] {X : Type} [AddCommGroup X]

lemma tailNorm_lower (hi x lo : A X) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x lo (2*s) ≤ 2*tailNorm hi lo s +
      (displacement id hi x + 2*displacement id x lo) :=
  tailNorm_nested_lower (V := A.S) (A := X) (shear id) hi x lo
    (tailNorm_swapWitness (S := A.S) (X := X) x lo) hs

lemma tailNorm_upper (hi x lo : A X) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm hi x (2*s) ≤ 2*tailNorm hi lo s +
      (2*displacement id hi x + displacement id x lo) :=
  tailNorm_nested_upper (V := A.S) (A := X) (shear id) hi x lo
    (tailNorm_swapWitness (S := A.S) (X := X) hi x) hs

variable [Alphabet X] {l u : ℝ} {x : A X}

lemma Caps.tailNorm_lower (hx : Caps l u x) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x (A.anchor X l) (2*s) ≤ 2*tailNorm (A.anchor X u) (A.anchor X l) s := by
  have h := StateSpace.tailNorm_lower (A.anchor X u) x (A.anchor X l) hs
  have hlow : Circuit.run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l :=
    hx.lower (fun a => Equiv.subRight a)
  simpa [displacement, hx.upper, hlow] using h

lemma Caps.tailNorm_anchor_lower (hx : Caps l u x) (s : ℝ) :
    s * tailNorm x (A.anchor X l) s ≤ 400 * ((u-l)^2 * width X) := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans
      (by have := width_nonneg X; positivity)
  have h := hx.tailNorm_lower (s := s/2) (by positivity)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have hx' := Buffered.tailNorm_anchor (A := A) X u l (s/2)
  rw [A.dist_anchor_sq] at hx'
  linear_combination s * h + 4*hx'

lemma Caps.tailNorm_anchor (hx : Caps l u x) (v s : ℝ) :
    s * tailNorm x (A.anchor X v) s ≤
      800 * ((u-l)^2 * width X) + 200 * ((l-v)^2 * width X) := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans
      (by have := width_nonneg X; positivity)
  have ht : 0 ≤ s/2 := by positivity
  have h := tailNorm_triangle x (A.anchor X l) (A.anchor X v) ht ht
  rw [add_halves] at h
  have hv := Buffered.tailNorm_anchor (A := A) X l v (s/2)
  rw [A.dist_anchor_sq] at hv
  linear_combination s*h + 2 * hx.tailNorm_anchor_lower (s/2) + 2 * hv

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel
