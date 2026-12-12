module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation
public import OAI.Combinatorics.DirectedWalk

/-!
# Displacement along a product

Leakage bounds for a matrix and its inverse control displacement. For block dilations a
forward estimate suffices. We propagate the bounds through a finite product and a final
perturbation.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.BlockShear OAI.Combinatorics

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open OAI.Analysis.MatrixNorm

open Matrix Filter Circuit Presentation Leakage
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold)
variable {A : ThermalReg w}

local notation "D" => double w

private lemma exists_quarterTurn [TightFix E] :
    ∃ q : D ⇝ D, (∀ i, q.mat i = !![0, -1; 1, 0]) ∧ run q (E.cold D) = E.cold D := by
  let Q := !![(0 : ℂ), -1; 1, 0]
  have h : Q * Q = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  let q : D ⇝ D :=
    ⟨fun _ => Q, fun _ => -Q,
      .tight (fun _ => show Q * -Q = 1 by rw [Matrix.mul_neg, h, neg_neg])
        (fun _ => show -Q * Q = 1 by rw [Matrix.neg_mul, h, neg_neg])
        (bound_const w Q) (bound_const w (-Q))⟩
  exact ⟨q, fun _ => rfl, TightFix.run_tight q (bound_const w Q) (bound_const w (-Q))⟩

private lemma run_quarterTurn (q : D ⇝ D)
    (mat : ∀ i, q.mat i = !![0, -1; 1, 0])
    (fix : run q (E.cold D) = E.cold D) (x y : E A) :
    run (q ⨷ idG) (P.paste y x) = P.paste x y := by
  have bd : Bound w (fun i => (-1 : Matrix (A i) (A i) ℂ)) 0 := (bound_one w).neg
  let minus : A ⇝ A :=
    ⟨fun _ => -1, fun _ => -1, .tight (by simp) (by simp) bd bd⟩
  have aux (x y : E A) :
      run (q ⨷ idG) (P.paste y x) = P.paste (run minus x) (run idG y) := by
    rw [← P.run_rev_paste, ← run_seq]
    apply P.run_block_paste
    refine .of_forall fun i => ?_
    rw [MatrixIso.mat_seq, MatrixIso.mat_par, MatrixIso.mat_par, mat, MatrixIso.mat_perm, MatrixIso.mat_idG,
      ← mul_kronecker_mul, mul_one]
    have h : !![0, -1; 1, 0] *
        (Equiv.swap 0 1 : Equiv.Perm (Fin 2)).pmat ℂ = !![-1, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Equiv.pmat_apply]
    rw [h]
    ext ⟨j,a⟩ ⟨k,b⟩
    fin_cases j <;> fin_cases k <;> norm_num [rowBlockDiagonal_apply, minus]
  have scalar : run minus x = x := by
    have d := P.dist_paste_sq (run minus x) (run idG x) x x
    rw [← aux, P.paste_self, run_par, fix, run_id, dist_self, dist_self] at d
    exact dist_eq_zero.mp (by nlinarith)
  rw [aux, scalar, run_id]

lemma dist_seq_le (a b : A ⇝ A) (x y z : E A) :
    dist (run (a ⨟ b) x) z ≤ dist (run a x) y + dist (run b y) z := by
  rw [run_seq]
  exact (dist_triangle _ (run b y) _).trans_eq (by rw [dist_run])

variable [ShearLaws] [TightFix E]

lemma exists_shearStep {a : PostMat A} (ha : Moderate w a) :
    ∃ g : D ◇ A ⇝ D ◇ A,
      (∀ i, g.mat i = (shearStep (a i)).val) ∧
      ∀ x y : E A, dist (run g (P.paste y x)) (P.paste x y) = P.leak x y a := by
  obtain ⟨q,mat,fix⟩ := exists_quarterTurn (E := E)
  refine ⟨(q ⨷ idG) ⨟ shear A a, fun i => ?_, fun x y => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_par, mat, MatrixIso.mat_idG, shearStep_factor,
      quarterTurn_kronecker, shear_mat _ ha]
  · rw [run_seq, run_quarterTurn P q mat fix, dist_comm]
    rfl

lemma exists_triple {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b) :
    ∃ g : D ◇ A ⇝ D ◇ A,
      (∀ i, g.mat i = (triple (a i) (b i)).val) ∧
      ∀ x y : E A, dist (run g (P.paste y x)) (P.paste x y) ≤
        2 * P.leak x y a + P.leak y x b := by
  obtain ⟨u,ma,da⟩ := exists_shearStep P ha
  obtain ⟨v,mb,db⟩ := exists_shearStep P hb
  refine ⟨u ⨟ (v ⨟ u), fun i => ?_, fun x y => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_seq, ma, mb, triple_factor]
  · refine ((dist_seq_le _ _ _ (P.paste x y) _).trans
      (add_le_add le_rfl (dist_seq_le _ _ _ (P.paste y x) _))).trans ?_
    rw [da,db]; exact le_of_eq (by ring)

lemma dist_run_le_leak_cross (x y : E A) (g : A ⇝ A)
    (h : Moderate w g.mat) (k : Moderate w g.back) :
    dist (run g x) y ≤ 2 * P.leak x y g.mat + P.leak y x g.back := by
  obtain ⟨v,m,d⟩ := exists_triple P h k
  have e : run v (P.paste y x) = P.paste (run (invG g) y) (run g x) := by
    apply P.run_block_paste
    refine .of_forall fun i => ?_
    rw [m, triple_exact _ _ (g.forward _) (g.backward _), MatrixIso.mat_invG]
    ext ⟨i',a⟩ ⟨j',b⟩
    rw [rowBlockDiagonal_apply]
    fin_cases i' <;> fin_cases j' <;> rfl
  have e' : dist (run (invG g) y) x = dist (run g x) y := by
    rw [← dist_run g, run_inv', dist_comm]
  refine le_trans ?_ (d x y)
  apply le_of_sq_le_sq _ dist_nonneg
  rw [e, P.dist_paste_sq, e']
  exact le_of_eq (by ring)

lemma dist_run_le_leak (x : E A) (g : A ⇝ A)
    (h : Moderate w g.mat) (k : Moderate w g.back) :
    dist (run g x) x ≤ 2 * P.leak x x g.mat + P.leak x x g.back :=
  dist_run_le_leak_cross P x x g h k

lemma dist_le_leak (x y : E A) :
    dist x y ≤ 2 * P.leak x y (fun _ => 1) + P.leak y x (fun _ => 1) := by
  have h := dist_run_le_leak_cross P x y idG (moderate_one w) (moderate_one w)
  rw [run_id] at h
  exact h

variable {M : ThermalReg w}

lemma exists_blockDilation {a : PostMat (M ◇ A)} (ha : Moderate w a) :
    ∃ g : ((D ◇ M) ◇ A) ⇝ ((D ◇ M) ◇ A),
      (∀ i, g.mat i = (blockDilation (a i)).val) ∧
      ∀ x : E A, dist (run g (E.cold (D ◇ M) ⊠ x)) (E.cold (D ◇ M) ⊠ x) ≤
        3 * P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) a := by
  obtain ⟨v,m,d⟩ := exists_triple P ha ha
  refine ⟨assocG ⨟ (v ⨟ invG assocG), fun i => ?_, fun x => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_seq, m, blockDilation_val, reshuffle, Equiv.reindex_pmat]
    rfl
  · have dx := d (E.cold M ⊠ x) (E.cold M ⊠ x)
    rw [P.paste_self] at dx
    rw [run_seq, run_seq, ← dist_run assocG, run_inv', ← E.pack_cold, run_assoc]
    exact dx.trans_eq (by ring)

lemma dist_run_blockDilation {a : PostMat (M ◇ A)} (ha : Moderate w a)
    (g : ((D ◇ M) ◇ A) ⇝ ((D ◇ M) ◇ A))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (a i)).val) (x : E A) :
    dist (run g (E.cold (D ◇ M) ⊠ x)) (E.cold (D ◇ M) ⊠ x) ≤
      3 * P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) a := by
  obtain ⟨_,m,d⟩ := exists_blockDilation P ha
  rw [E.run_congr (hg.mono fun i e => e.trans (m i).symm)]
  exact d x

/-- Composable word of steps of leakage at most `r`: crude exponential
estimate suitable for words of bounded length. -/
lemma leak_chain {J : Type*} {s t : J → E A} {x y : E A} {l : List J}
    (h : IsDirectedWalk s t l x y) {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat A) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, P.leak (s j) (t j) (a j) ≤ r) :
    P.leak x y (fun i => (l.map fun j => a j i).prod) ≤ 4 ^ l.length * r := by
  induction l generalizing y with
  | nil =>
    cases IsDirectedWalk.iff_nil.mp h
    simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul, P.law.one]
  | cons j l ih =>
    obtain ⟨rfl, wt⟩ := IsDirectedWalk.iff_cons.mp h
    have ha' k (hk : k ∈ l) := ha k (List.mem_cons_of_mem _ hk)
    have hl' k (hk : k ∈ l) := hl k (List.mem_cons_of_mem _ hk)
    have tl := ih wt ha' hl'
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine (P.law.mul _ (s j) _ (ha j List.mem_cons_self) (moderate_prod l ha')).trans ?_
    rw [pow_succ]
    have : r ≤ 4 ^ l.length * r := le_mul_of_one_le_left hr
      (one_le_pow₀ (by norm_num))
    linarith [hl j List.mem_cons_self]

lemma leak_range (x : ℕ → E A) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (a : ℕ → PostMat A) (ha : ∀ j < n, Moderate w (a j))
    (hl : ∀ j < n, P.leak (x j) (x (j+1)) (a j) ≤ r) :
    P.leak (x 0) (x n)
      (fun i => ((List.range n).reverse.map fun j => a j i).prod) ≤ 4 ^ n * r := by
  simpa only [List.length_reverse, List.length_range] using
    leak_chain P (IsDirectedWalk.range x n) hr a
      (fun j h => ha j (List.mem_range.mp (List.mem_reverse.mp h)))
      (fun j h => hl j (List.mem_range.mp (List.mem_reverse.mp h)))

section Perturb

variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

omit [TightFix E] in
lemma leak_perturb (tail : P.Tailed fee) (x y o : E A) {s : ℝ} (hs : 0 ≤ s)
    {d : ℝ} (hx : fee x o s ≤ d) (hy : fee o y s ≤ d)
    {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b)
    (h : P.leak o o (scale w (2*s) (fun i => b i - a i)) = 0) :
    P.leak x y b ≤ P.leak x y a + 12*d := by
  have sh : Moderate w (scale w (2*s) (fun i => b i - a i)) :=
    (hb.sub ha).scale _
  have sl := P.law.slide tail x y o o hs hx hy sh
  rw [h, mul_zero, zero_add, scale_scale, neg_add_cancel, scale_zero] at sl
  have add := P.law.add x y ha (hb.sub ha)
  simpa only [add_sub_cancel] using add.trans (add_le_add le_rfl sl)

lemma leak_perturb_cold (tail : P.Tailed fee) (x y : E A) {s : ℝ} (hs : 0 ≤ s)
    {d : ℝ} (hx : fee x (E.cold A) s ≤ d) (hy : fee (E.cold A) y s ≤ d)
    {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b)
    (h : Bound w (fun i => b i - a i) (-(2*s))) :
    P.leak x y b ≤ P.leak x y a + 12*d :=
  leak_perturb P tail x y _ hs hx hy ha hb
    (P.law.cold A ((h.scale _).mono (by rw [add_neg_cancel])))

/-- In a closed walk with bounded leakage, a tail estimate controls the effect of perturbing
the matrix product. This bounds the displacement of the block dilation, including for
representatives of ultralimit states. -/
lemma dist_run_chain (tail : P.Tailed fee)
    {J : Type*} {l : List J} {s t : J → E (M ◇ A)} (x : E A)
    (h : IsDirectedWalk s t l (E.cold M ⊠ x) (E.cold M ⊠ x))
    {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat (M ◇ A)) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, P.leak (s j) (t j) (a j) ≤ r)
    {R d : ℝ} (hR : 0 ≤ R)
    (hx : fee (E.cold M ⊠ x) (E.cold (M ◇ A)) R ≤ d)
    (hy : fee (E.cold (M ◇ A)) (E.cold M ⊠ x) R ≤ d)
    (b : PostMat (M ◇ A)) (hb : Moderate w b)
    (err : Bound w (fun i => b i - (l.map fun j => a j i).prod) (-(2*R)))
    (g : ((D ◇ M) ◇ A) ⇝ ((D ◇ M) ◇ A))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (b i)).val) :
    dist (run g (E.cold (D ◇ M) ⊠ x)) (E.cold (D ◇ M) ⊠ x) ≤
      3 * (4 ^ l.length * r + 12*d) :=
  (dist_run_blockDilation P hb g hg x).trans
    (mul_le_mul_of_nonneg_left
      ((leak_perturb_cold P tail _ _ hR hx hy (moderate_prod l ha) hb err).trans
        (add_le_add (leak_chain P h hr a ha hl) le_rfl)) (by norm_num))

end Perturb

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration
