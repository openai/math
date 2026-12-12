module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Entrywise
import OAI.NumberTheory.Transcendence.Shared.TaylorShift
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Holomorphic families near the identity

Close the LocalBound node (§F3 of MH). On a disk of matrices close to
identity, factor by fixed-axis shears with holomorphic coefficients,
expand the coefficients in Taylor series, and implement each degree
with a shared controlled gate payment and free *constant* block
unitaries, using Entrywise. At degree n we can use its estimate with
a=n (disk parameter is exponentially small), so the bills are
summable geometrically, independently of the number of blocks.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic

open Circuit ComplexGL Filter Topology Metric

abbrev Bit := Fin 2
abbrev D := closedBall (0:ℂ) 1
abbrev Hol (f : ℂ → ℂ) := DiffContOnCl ℂ f (ball 0 1)

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma det_block (g : Q → ComplexGL Bit) :
    (block g).val.det = ∏ q, (g q).val.det :=
  (Matrix.det_reindex_self (Equiv.prodComm ..)
    (Matrix.blockDiagonal (fun q => (g q).val))).trans (Matrix.det_blockDiagonal _)

variable [Alphabet Q] {A : StateSpace} {k C : ℝ} (T : MatrixAction A k C)
  {X : Type} [Alphabet X] {l u : ℝ} {x : A X}
  (hl : |l| ≤ 2) (hu : |u| ≤ 2) (hx : Switchable x l id)
  (δ : X → ℂ) (hδ : ∀ a, ‖δ a‖ ≤ Real.exp (-k))

section shear

variable {i j : Bit} (h : i ≠ j)

def charge (x : A X) (u : ℝ) (w : X → Q → ℂ) : ℝ :=
  T.bill x u (fun a => block (fun q => additive h (w a q)))

lemma charge_zero :
    charge T h x u (0 : X → Q → ℂ) = 0 := by
  simp [charge, show (fun _ : Q => (1 : ComplexGL Bit)) = 1 from rfl,
    show (fun _ : X => (1 : ComplexGL (Q × Bit))) = 1 from rfl]

lemma charge_add (f g : X → Q → ℂ) :
    charge T h x u (f + g) ≤ charge T h x u f + charge T h x u g := by
  unfold charge
  refine le_trans (le_of_eq ?_) (T.bill_mul ..)
  congr 1
  funext a
  rw [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  exact additive_add ..

include hl hu hx

lemma charge_cts : Continuous (charge (Q := Q) T h x u) := by
  have : Finite X := Alphabet.finite
  rw [← continuousOn_univ]
  apply T.bill_continuousOn _ _ (Entrywise.soft T hl hu hx)
  · intro a p r
    simp only [block_apply, additive_val, Matrix.transvection, Matrix.add_apply,
      Matrix.single, Matrix.of_apply]
    split_ifs <;> fun_prop
  · intro z _ a
    simp [det_block, Matrix.det_transvection_of_ne _ _ h]

lemma charge_series {F : X → Q → ℂ} {G : ℝ}
    (f : ℕ → X → Q → ℂ) (g : ℕ → ℝ)
    (hf : ∀ a q, HasSum (fun n => f n a q) (F a q)) (hg : HasSum g G)
    (hb : ∀ n, charge T h x u (f n) ≤ g n) :
    charge T h x u F ≤ G := by
  have he : Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 F) := by
    refine tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (fun q => ?_))
    simp only [Finset.sum_apply]
    exact (hf a q).tendsto_sum_nat
  apply le_of_tendsto_of_tendsto' ((charge_cts T hl hu hx h).continuousAt.tendsto.comp he)
    hg.tendsto_sum_nat
  intro n
  simp only [Function.comp_apply]
  induction n with
  | zero => simp [charge_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (charge_add ..).trans (add_le_add ih (hb n))

include hδ

lemma charge_bound (f : Q → ℂ → ℂ) (hf : ∀ q, Hol (f q))
    (hb : ∀ q z, z ∈ D → ‖f q z‖ ≤ 2) :
    charge T h x u (fun a q => f q (δ a)) ≤ diskBound C / 4 := by
  apply charge_series T hl hu hx h
    (fun n a q => tcoeff (f q) 0 n * δ a ^ n)
    (fun n => 64 * C * Real.exp (-(n:ℝ) / (2*C)))
  · intro a q
    have ha : δ a ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
      ((hδ a).trans_lt (Real.exp_lt_one_iff.mpr (by linarith [T.one_le_k])))
    simpa [tcoeff, mul_comm] using hasSum_tcoeff_shift (hf q).1 ha 0
  · have hc : 0 < C := zero_lt_one.trans_le T.one_le_C
    have hlt : Real.exp (-1/(2*C)) < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    convert! (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (64 * C) using 1
    · ext n
      rw [← Real.exp_nat_mul]
      ring_nf
    · unfold diskBound
      ring
  · intro n
    apply Entrywise.block_bill T hl hu hx (Nat.cast_nonneg n) h
    · intro a
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hδ a) n
    · intro q
      simpa using norm_tcoeff_le zero_lt_one (hf q)
        (fun z hz => hb q z (sphere_subset_closedBall hz)) n

end shear

/-- Four shear chart obtained by fixing an upper shift on the right. -/
def mid (M : Matrix Bit Bit ℂ) := M 0 0 + M 0 1
def west (M : Matrix Bit Bit ℂ) := (M 1 0 + (M 1 1 - 1)) / mid M
def east (M : Matrix Bit Bit ℂ) := (M 0 0 - 1) / mid M

lemma up : (0:Bit) ≠ 1 := by decide
lemma down : (1:Bit) ≠ 0 := by decide

lemma factor (g : ComplexGL Bit) (hd : g.val.det = 1) (hn : mid g.val ≠ 0) :
    g = additive down (west g.val) * additive up (mid g.val) *
      additive down (east g.val) * additive up (-1) := by
  rw [additive_neg, eq_mul_inv_iff_mul_eq]
  rw [Matrix.det_fin_two] at hd
  ext i j
  unfold west east mid
  unfold mid at hn
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf
  linear_combination -hd

lemma estimates (M : Matrix Bit Bit ℂ) (h : ∀ i j, ‖(M - 1) i j‖ ≤ 1/10) :
    mid M ≠ 0 ∧ ‖west M‖ ≤ 2 ∧ ‖mid M‖ ≤ 2 ∧ ‖east M‖ ≤ 2 := by
  have h00 : ‖M 0 0 - 1‖ ≤ 1/10 := by simpa using h 0 0
  have h11 : ‖M 1 1 - 1‖ ≤ 1/10 := by simpa using h 1 1
  have h01 : ‖M 0 1‖ ≤ 1/10 := by simpa using h 0 1
  have h10 : ‖M 1 0‖ ≤ 1/10 := by simpa using h 1 0
  have he : ‖mid M - 1‖ ≤ 1/10 + 1/10 := by
    rw [mid, add_sub_right_comm]
    exact (norm_add_le ..).trans (add_le_add h00 h01)
  have hm := (abs_norm_sub_norm_le ..).trans he
  rw [norm_one, abs_le] at hm
  have hp : 0 < ‖mid M‖ := by linarith
  rw [west, east, norm_div, norm_div, div_le_iff₀ hp, div_le_iff₀ hp]
  refine ⟨norm_pos_iff.mp hp, ?_, by linarith, by linarith⟩
  exact (norm_add_le ..).trans (by linarith)

lemma hol_mul {f g : ℂ → ℂ} (hf : Hol f) (hg : Hol g) : Hol (f*g) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

include hl hu hx hδ

theorem reel {g : ℂ → Q → ComplexGL Bit} (hg : HolomorphicDisk g)
    (hsmall : ∀ z ∈ D, ∀ q i j, ‖((g z q).val - 1) i j‖ ≤ 1/10) :
    T.bill x u (fun a => block (g (δ a))) ≤ diskBound C := by
  have est (q z) (hz : z ∈ D) := estimates _ (hsmall z hz q)
  have holo (q i j) : Hol (fun z => (g z q).val i j) :=
    ⟨hg.differentiableOn q i j,
      (hg.continuousOn q i j).mono closure_ball_subset_closedBall⟩
  have hm (q) : Hol (fun z => mid (g z q).val) :=
    DiffContOnCl.add (holo q 0 0) (holo q 0 1)
  have hi (q) : Hol (fun z => (mid (g z q).val)⁻¹) :=
    DiffContOnCl.inv (hm q)
      (fun z hz => (est q z (closure_ball_subset_closedBall hz)).1)
  have hconst : Hol (fun _ => (1:ℂ)) := diffContOnCl_const
  have hw (q) : Hol (fun z => west (g z q).val) := by
    simp only [west, div_eq_mul_inv]
    exact hol_mul (DiffContOnCl.add (holo q 1 0)
      (DiffContOnCl.sub (holo q 1 1) hconst)) (hi q)
  have he (q) : Hol (fun z => east (g z q).val) := by
    simp only [east, div_eq_mul_inv]
    exact hol_mul (DiffContOnCl.sub (holo q 0 0) hconst) (hi q)
  have h1 := charge_bound T hl hu hx δ hδ down _ hw
    (fun q z hz => (est q z hz).2.1)
  have h2 := charge_bound T hl hu hx δ hδ up _ hm
    (fun q z hz => (est q z hz).2.2.1)
  have h3 := charge_bound T hl hu hx δ hδ down _ he
    (fun q z hz => (est q z hz).2.2.2)
  have h4 := charge_bound T hl hu hx δ hδ up
    (fun (_:Q) _ => -1) (fun _ => diffContOnCl_const)
    (by intros; norm_num)
  unfold charge at h1 h2 h3 h4
  have h12 := (T.bill_mul ..).trans (add_le_add h1 h2)
  have h123 := (T.bill_mul ..).trans (add_le_add h12 h3)
  have hall := (T.bill_mul ..).trans (add_le_add h123 h4)
  refine le_trans (le_of_eq ?_) (hall.trans_eq (by ring))
  congr 1
  funext a
  simp only [Pi.mul_apply, ← block.map_mul]
  congr 1
  funext q
  have ha : δ a ∈ D := mem_closedBall_zero_iff.mpr
    ((hδ a).trans (Real.exp_le_one_iff.mpr (by linarith [T.one_le_k])))
  exact factor _ (hg.det _ ha q) (est q _ ha).1

omit hl hu hx hδ

lemma shrink {k : ℝ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-4 * k)) :
    ‖(20:ℂ) * k * z‖ ≤ Real.exp (-k) := by
  have h0 : 0 ≤ k := by linarith
  norm_num [norm_mul, abs_of_nonneg h0]
  have h1 : 20 ≤ Real.exp 3 := by
    calc
      (20:ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr; exact Real.exp_one_gt_d9.le
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : k ≤ Real.exp (3*k - 3) := by linarith [Real.add_one_le_exp (3*k - 3)]
  refine le_trans (mul_le_mul (mul_le_mul h1 h2 h0 (by positivity)) hz
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

include hl hu hx

theorem fee_tiny {w : Q → ℂ} (hw : ∀ q, ‖w q‖ ≤ 1)
    {z : X → ℂ} (hz : ∀ a, ‖z a‖ ≤ Real.exp (-4 * k)) :
    T.fee x u w z ≤ diskBound C := by
  let f (ζ : ℂ) (q : Q) (i : Bit) := pairFreq w (q,i) * ζ / 20
  let g (ζ : ℂ) (q : Q) := wave (f ζ q)
  have hd (q : Q) (i j : Bit) : Differentiable ℂ (fun ζ => (g ζ q).val i j) := by
    simp only [g, f, wave_val, Matrix.diagonal_apply]
    split <;> fun_prop
  have hg : HolomorphicDisk g := {
    continuousOn q i j := (hd q i j).continuous.continuousOn
    differentiableOn q i j := (hd q i j).differentiableOn
    det ζ _ q := by
      simp [g, f, Matrix.det_diagonal, Fin.prod_univ_two,
        pairFreq, ← Complex.exp_add, neg_div] }
  have hs : ∀ ζ ∈ D, ∀ q i j, ‖((g ζ q).val - 1) i j‖ ≤ 1/10 := by
    intro ζ hζ q i j
    have hf : ‖f ζ q i‖ ≤ 1/20 := by
      have hw' : ‖pairFreq w (q,i)‖ ≤ 1 := by
        unfold pairFreq; split; exact hw _; simpa using hw q
      have hζ' := mem_closedBall_zero_iff.mp hζ
      norm_num [f]
      grw [hw', hζ']
      norm_num
    simp only [g, wave_val, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split
    · exact (Complex.norm_exp_sub_one_le (hf.trans (by norm_num))).trans (by linarith)
    · norm_num
  have hb := reel T hl hu hx (fun a => 20 * k * z a)
    (fun a => shrink T.one_le_k (hz a)) hg hs
  unfold fee
  refine le_trans (le_of_eq ?_) hb
  congr 1
  funext a
  unfold g ticket
  rw [block_wave]
  congr 1
  funext ⟨q,i⟩
  simp only [Function.uncurry, f]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Holomorphic

namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound

public theorem of_estimates : LocalBound where
  soft T := fun hl hu _ hx => Entrywise.soft T hl hu hx
  tiny_reel T := fun hl hu _ hx _ hg hs _ hδ => Holomorphic.reel T hl hu hx _ hδ hg hs
  tiny_fee T := fun hl hu _ hx _ hw _ hz => Holomorphic.fee_tiny T hl hu hx hw hz

end OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LocalBound
