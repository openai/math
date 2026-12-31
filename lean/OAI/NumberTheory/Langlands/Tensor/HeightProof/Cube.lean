module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Block
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Scaffold
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Flash
public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI

/-! Cube proposition: a profitable tile yields a local
opportunity (`Flash`). On the layout take a power of the
tile block together with scaffold. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X Y K : Type} [Field K]

private theorem large {R : Comparisons K} {W : Window R} {A : ℝ}
    [Fintype Y] {σ : W.Spec → Price Y K}
    {j : W.B → Y} {π : Y → W.B}
    (law : ∀ p, (σ p).Law .trivial)
    (eq : ∀ p, (σ p).along j = p.1)
    (cap : ∀ p y, (σ p).gap .trivial y (j (π y)) ≤ W.move A p)
    {N : ℕ} (hN : 0 < N) :
    ∃ m : ℕ, 0 < m ∧ Real.log (Fintype.card Y) ≤ (N*m : ℕ) ∧
      ∀ p, (σ p).width .trivial univ * Real.log (Fintype.card Y) ≤ (N*m : ℕ) := by
  let C := W.w + max A W.w
  let B := ∑ _y : Y, C
  have width p : (σ p).width .trivial univ ≤ B := by
    let x : W.B := Classical.ofNonempty
    apply ((law p).width_star _ (j x)).trans
    apply sum_le_sum
    intro y _
    apply ((law p).gap_triangle _ (j (π y)) _).trans
    apply add_le_add
    · rw [← Price.along_gap, eq p]; exact spectrum_gap p.2 _ _
    · rw [Price.gap_comm]
      apply (cap p y).trans
      unfold Window.move
      split; exact le_max_left ..; exact le_max_right ..
  let L := Real.log (Fintype.card Y)
  have hl : 0 ≤ L := log_card_nonneg _
  obtain ⟨m,h⟩ := exists_nat_gt (max L (B*L))
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  have : (m : ℝ) ≤ (N*m : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left m hN
  exact ⟨m, by exact_mod_cast hl.trans_lt hx, hx.le.trans this, fun p =>
    (mul_le_mul_of_nonneg_right (width p) hl).trans (hy.le.trans this)⟩

private theorem budget {R : Comparisons K} (W : Window R) {A k : ℝ}
    (hk : A + 3 ≤ k) (one : 1 ≤ k) (h : ℝ) (p : W.Spec) :
    k * (h-90) + (W.move A p + 3) ≤ k * upper W.U h (h+W.w+3) p := by
  unfold Window.move upper
  split
  · linarith
  · linarith [le_mul_of_one_le_left W.pos.le one]

variable [NumberField K] {H : Price X K} {S : Stage K} (t : Tile S H)

private theorem assemble (hh : H.Law .trivial)
    {W : Window (Modular (K := K))} {A Z : ℝ} {k : ℕ}
    (one : 0 < k) (hk : A + 3 ≤ k)
    (big : k*(t.h-1) ≤ Z*Real.log 2)
    (grid : ∀ J, 0 < J → Nonempty (Layout H t.test t.tests W A Z J)) :
    Flash S W.U t.h (t.h+W.w+3) := by
  intro δ hd
  obtain ⟨J,hj,both⟩ := divide t.l (lt_min hd zero_lt_one)
  obtain ⟨tiny,small⟩ := le_min_iff.mp both
  obtain ⟨L⟩ := grid J hj
  obtain ⟨N,d,σ,hN,dne,low,law,eq,cap,menu⟩ := t.block hh hj L
  obtain ⟨m,hm,hn,hw⟩ := large law eq cap hN
  obtain ⟨g,gne,wire,cert⟩ :=
    scaffold S (L.j ∘ L.π) (N*m) law (W.move A) cap hn hw small
  refine ⟨k*(N*m), L.Y, inferInstance, inferInstance, L.j, d^(k*m)*g, σ, t.l/J,
    by positivity, mul_ne_zero (pow_ne_zero _ dne) gne, div_pos t.pos (by positivity),
    tiny, ?_, fun p => ⟨law p,eq p⟩, ?_⟩
  · intro q hq respects mem good
    rw [value_mul hq (pow_ne_zero _ dne) gne]
    by_cases close : ∀ y, q.gap .trivial y (L.j (L.π y)) ≤ Z
    · apply le_add_of_le_of_nonneg _ (value_nonneg hq _)
      rw [value_pow hq dne]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (low q hq respects ⟨⟨_,mem⟩,good,rfl⟩ close) (by positivity))
      push_cast; apply le_of_eq; ring
    · apply le_add_of_nonneg_of_le (value_nonneg hq _) _
      push Not at close
      obtain ⟨y,far⟩ := close
      apply le_trans _ (wire q hq y)
      apply le_trans _ (mul_le_mul_of_nonneg_right far.le (mul_nonneg (by positivity) ln_pos.le))
      rw [Nat.cast_mul, mul_comm (k:ℝ), mul_assoc, mul_left_comm Z]
      exact mul_le_mul_of_nonneg_left big (by positivity)
  · apply (((menu.pow law (k*m)).mul law cert)).mono
    intro p
    rw [Pi.add_apply]
    push_cast
    have h := budget W hk (by exact_mod_cast one) t.h p
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (N:ℝ)*m by positivity)]

theorem cube [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [Nontrivial X]
    [ModularAPI] [PlacementAPI] [ExtensionAPI] [ModularExtensionAPI] [CurvatureAPI]
    (mini : H.ModularMinimal Modular) (hom : H.Homogeneous) :
    ∃ (W : Window (Modular (K := K))) (b : ℝ), Flash S W.U t.h b := by
  obtain ⟨A,ha,use_grid⟩ :=
    layout ModularAPI.rules ModularAPI.simulation mini hom t.test t.tests
  obtain ⟨k,hk⟩ := exists_nat_gt (A+3)
  have kp : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) from (by positivity : 0 < A+3).trans hk)
  let Z := max 0 (k*(t.h-1) / Real.log 2)
  obtain ⟨W,grid⟩ := use_grid Z (le_max_left ..)
  exact ⟨W, _, assemble t mini.toLaw kp hk.le ((div_le_iff₀ ln_pos).mp (le_max_right ..)) grid⟩

end OAI.NumberTheory.Langlands.Tensor.HeightProof
