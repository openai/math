module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Straight

/-!
# Depth-one polylog quotient at roots of unity

Use the frame given by the straight path and the two infinitesimal
inertias. Crucially, rotating from 1 to a root-of-unity pole makes
the second inertia independent of which root, because one can treat
a root-of-unity change in initial direction as identity for purposes
of path rationality. Thus the conjugating associator has trivial pure
first-letter part.

The coordinates on the empty word and on the word of `d` first
letters followed by the second give a quotient in de Rham coordinates:
the extension with parameter `pathLi` (to be identified in applications
with the analytic polylog when `d > 0`).

For poles 0, 1 the chosen frame has vanishing adjacent periods and hence
any normal frame has rational normalized adjacent periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open MixedTate Matrix Series Tangent

/-- Negative straight-path coefficient (weight `d+1`). -/
def pathLi (d : ℕ) (ξ : ℂˣ) : ℂ :=
  -straight (liPole ξ) (List.replicate d false ++ [true])

abbrev liMatrix (ξ : ℂˣ) (n : ℕ) :=
  pathMatrix (liPole ξ) (0, 1) (1, -1) n

def liProjection (d : ℕ) : Matrix (Fin 2) (Word Bool (d+1)) ℂ :=
  of fun i w => ![if w = ⟨List.replicate d false ++ [true], by simp⟩ then -1 else 0,
                    if w = ⟨[], by simp⟩ then 1 else 0] i


lemma liProjection_mulVec (d : ℕ) (v : Word Bool (d+1) → ℂ) :
    liProjection d *ᵥ v =
      ![-v ⟨List.replicate d false ++ [true], by simp⟩, v ⟨[], by simp⟩] := by
  funext i
  fin_cases i <;> simp [liProjection, mulVec, dotProduct]

lemma liProjection_msurj (d : ℕ) : Function.Surjective (liProjection d).mulVec := by
  intro v
  refine ⟨fun w => if w.val = [] then v 1 else -v 0, ?_⟩
  rw [liProjection_mulVec]
  funext i
  fin_cases i <;> simp

lemma log_rat_of_fin_order (ξ : ℂˣ) (h : IsOfFinOrder ξ) :
    ∃ q : ℚ, Complex.log ξ = q • tatePeriod := by
  obtain ⟨n, hn, he⟩ := (Units.isOfFinOrder_val.mpr h).exists_pow_eq_one
  rw [← Complex.exp_log ξ.ne_zero, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at he
  obtain ⟨k, hk⟩ := he
  change _ = _ * tatePeriod at hk
  use (k : ℚ) / n
  rw [Rat.smul_def]
  push_cast
  rw [div_mul_eq_mul_div, ← hk, mul_div_cancel_left₀]
  exact_mod_cast hn.ne'

lemma PathRat.one_change_direction {α : Type} [Finite α] (p : α ↪ ℂ)
    (i : α) (x y : Endpoint ℂ) (hx : x.1 = p i) (hy : y.1 = p i)
    (h : IsOfFinOrder (y.2 / x.2)) (n) :
    (1 : TWords ℂ α n) ∈ PathRat p x y n := by
  let ξ := y.2 / x.2
  let d := Complex.log ξ
  have ht := IsTraverse.change_direction p x y (hx.trans hy.symm) d (by
    rw [show Complex.exp d = ξ from Complex.exp_log ξ.ne_zero]
    simp [ξ])
  rw [residue_eq_X p _ i hx] at ht
  have h1 := ht.mem n
  rw [trunc_exp, map_smul, trunc_X] at h1
  have h2 : -d • X i ∈ PathRat p x x n := by
    obtain ⟨q, hq⟩ := log_rat_of_fin_order ξ h
    change d = _ at hq
    rw [neg_smul, hq, smul_assoc]
    exact neg_mem ((PathRat p x x n).smul_mem _ (PathRat.inertia_mem p x n i hx))
  have h3 := PathRat.mul_mem h1 (PathRat.exp_mem h2 (by simp))
  rwa [← exp_add_smul, add_neg_cancel, zero_smul, exp_zero] at h3

namespace LiFrame

local notation "A" => straight (liPole 1)
local notation "s" => ((0, 1) : Endpoint ℂ)

lemma clear_root {ξ : ℂˣ} (h : IsOfFinOrder ξ) : Clear (liPole ξ) :=
  liPole_clear ξ ((Units.isOfFinOrder_val.mpr h).norm_eq_one.le)

lemma clear_one : Clear (liPole 1) := clear_root .one

lemma rotated {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n : ℕ) :
    trunc (Bound.le_top _) A ∈
      PathRat (liPole ξ) s ((ξ : ℂ)⁻¹, -ξ⁻¹) n := by
  have h := (traverse_straight clear_one).affine (q:=liPole ξ) id ξ⁻¹ 0 (by
    intro b; cases b <;> simp)
  simp [poleAffine] at h
  have h1 := PathRat.one_change_direction (liPole ξ) false s (0, ξ⁻¹)
    rfl rfl (by simpa using hξ.inv) n
  simpa using PathRat.mul_mem (h.mem n) h1

def gen : Bool → Words ℂ Bool
  | false => X false
  | true => antipode A * X true * A

/-- Normalize separately from `gen` so its leading part is independent of Tate factors. -/
def column (ξ : ℂˣ) (l : List Bool) : Words ℂ Bool :=
  straight (liPole ξ) * (l.map gen).prod

lemma gen_mem {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n : ℕ) (b : Bool) :
    tatePeriod • trunc (Bound.le_top _) (gen b) ∈ PathRat (liPole ξ) s s n := by
  cases b
  · rw [gen, trunc_X]
    exact PathRat.inertia_mem _ _ _ _ rfl
  · rw [gen, map_mul, map_mul, trunc_antipode, trunc_X,
      ← smul_mul_assoc, ← mul_smul_comm]
    exact PathRat.mul_mem
      (PathRat.mul_mem (PathRat.antipode_mem (rotated hξ n))
        (PathRat.inertia_mem _ _ _ _ rfl)) (rotated hξ n)

lemma column_mem {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n : ℕ) (l) :
    tatePeriod ^ l.length • trunc (Bound.le_top _) (column ξ l) ∈
      PathRat (liPole ξ) s (1, -1) n := by
  rw [column, map_mul, ← mul_smul_comm]
  refine PathRat.mul_mem ((traverse_straight (clear_root hξ)).mem _) ?_
  induction l with
  | nil => simpa using PathRat.one_mem (liPole ξ) s n
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ']
    rw [← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact PathRat.mul_mem (gen_mem hξ n b) ih

lemma A_order : (A-1).OrderGE 2 := by
  intro l hl
  cases l with
  | nil => simp only [← aug_apply, map_sub, (traverse_straight clear_one).aug, map_one, sub_self]
  | cons b l =>
    cases l with
    | nil =>
      rw [Series.sub_apply, straight_letter clear_one _ (by cases b <;> simp)]
      simp
    | cons => simp at hl

lemma gen_order (b) : (gen b - X b).OrderGE 3 := by
  cases b
  · simp [gen]
  · have h : (antipode A-1).OrderGE 2 := by
      have h1 : antipode (1 : Words ℂ Bool) = 1 := by simp
      rw [← h1, ← map_sub]
      intro l hl
      rw [antipode_apply, A_order _ (by simpa using hl), mul_zero]
    rw [gen, show antipode A * X true * A - X true =
      (antipode A-1) * X true * A + X true * (A-1) from by noncomm_ring]
    exact ((h.mul (orderGE_X _)).mul_right _).add ((orderGE_X _).mul A_order)

lemma aug_gen (b) : aug (gen b) = 0 := by cases b <;> simp [gen]

lemma prod_order (l : List Bool) :
    ((l.map gen).prod - W l).OrderGE (l.length + 2) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, W_cons, List.length_cons,
        show gen b * (l.map gen).prod - X b * W l =
          (gen b - X b) * (l.map gen).prod + X b * ((l.map gen).prod - W l) from by
            rw [sub_mul, mul_sub]; abel]
    exact (((gen_order b).mul (orderGE_prod aug_gen l)).mono (by omega)).add
      (((orderGE_X b).mul ih).mono (by omega))

lemma column_order (ξ : ℂˣ) {r : ℕ} (hr : r ≤ 2) (l)
    (h : (straight (liPole ξ) - 1).OrderGE r) :
    (column ξ l - W l).OrderGE (l.length + r) := by
  rw [column, show straight (liPole ξ) * (l.map gen).prod - W l =
    (straight (liPole ξ) - 1) * (l.map gen).prod + ((l.map gen).prod - W l) from by
      rw [sub_mul, one_mul]; abel]
  exact ((h.mul (orderGE_prod aug_gen l)).mono (by omega)).add
    ((prod_order l).mono (by omega))

def matrix {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n : ℕ) : TMatrix (Word Bool n) :=
  .ofMatrix (fun i => i.val.length)
    (Matrix.of fun i j => tatePeriod ^ j.val.length * column ξ j i)
    (by
      have h : (straight (liPole ξ) - 1).OrderGE 1 := by
        rw [orderGE_one, map_sub, (traverse_straight (clear_root hξ)).aug, map_one, sub_self]
      intro i j hij
      dsimp only at hij
      have he := column_order ξ (by decide : 1 ≤ 2) j.val h i.val (by omega)
      rw [Series.sub_apply, W_apply, sub_eq_zero] at he
      rw [Matrix.of_apply, he]
      simp only [← BWord.ext_iff, iff_true_intro (show Bound.top.Allows i.val.length from trivial),
        and_true, eq_comm (a:=j) (b:=i)]
      split
      · subst j; simp
      · simp)

lemma matrix_col {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n) (j : Word Bool n) :
    (matrix hξ n).P.val.col j =
      (tatePeriod ^ j.val.length •
        trunc (Bound.le_top _) (column ξ j)).coeff := by
  funext i
  rw [coeff_eq, Series.smul_apply, trunc_apply _ _ i.isLe]
  rfl

lemma bet_eq [FreeLine] {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n) :
    (matrix hξ n).bet = (liMatrix ξ n).bet := by
  apply TMatrix.bet_eq_of_col
  intro j
  rw [matrix_col, liMatrix, pathMatrix_mem_bet]
  exact column_mem hξ n _

private lemma drop_pure {f g : Words ℂ Bool} (hg : aug g = 0)
    (hf : ∀ k, f (List.replicate k false) = if k = 0 then 1 else 0)
    (d : ℕ) :
    (f * g) (List.replicate d false ++ [true]) =
      g (List.replicate d false ++ [true]) := by
  rw [Series.mul_apply _ _ (by trivial), sum_splits]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have h : f [] = 1 := hf 0
    simp [h]
  · intro k hk hk'
    simp at hk
    by_cases hkd : k ≤ d
    · rw [List.take_append_of_le_length (by simpa), List.take_replicate,
        hf, min_eq_left hkd, ite_eq_right hk', zero_mul]
    · rw [List.drop_eq_nil_of_le (by simpa using (show d+1 ≤ k by omega)),
        ← aug_apply, hg, mul_zero]

private lemma pure {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (k : ℕ) :
    straight (liPole ξ) (List.replicate k false) = if k = 0 then 1 else 0 := by
  split
  · subst k
    exact (traverse_straight (clear_root hξ)).aug
  · rename_i hk
    have h := (shuffle_straight (clear_root hξ)).factorial_mul_replicate false k
    rw [straight_letter (clear_root hξ) _ (.inl rfl), zero_pow hk, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)

lemma aug_prod (l : List Bool) :
    aug (l.map gen).prod = if l = [] then 1 else 0 := by
  cases l <;> simp [aug_gen]

lemma prod_depth (l : List Bool) (d : ℕ) :
    (l.map gen).prod (List.replicate d false ++ [true]) =
      if l = List.replicate d false ++ [true] then 1 else 0 := by
  induction l generalizing d with
  | nil => simp [Series.one_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    cases a
    · rw [gen]
      cases d with
      | zero =>
        rw [List.replicate_zero, List.nil_append, X_mul_apply_cons _ _ _ (by trivial)]
        simp
      | succ d =>
        rw [List.replicate_succ, List.cons_append, X_mul_apply_cons _ _ _ (by trivial), ih]
        simp
    · have hp (k) : antipode A (List.replicate k false) = if k = 0 then 1 else 0 := by
        rw [antipode_apply, List.reverse_replicate, pure .one]
        split <;> simp_all only [List.length_replicate, pow_zero, mul_one, mul_zero]
      rw [gen, mul_assoc, mul_assoc, drop_pure (by simp) hp]
      cases d with
      | zero =>
        rw [List.replicate_zero, List.nil_append, X_mul_apply_cons _ _ _ (by trivial),
          ← aug_apply, map_mul, (traverse_straight clear_one).aug, one_mul, aug_prod]
        simp
      | succ d =>
        rw [List.replicate_succ, List.cons_append, X_mul_apply_cons _ _ _ (by trivial)]
        simp

lemma column_depth {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) {l} (hl : l ≠ []) (d : ℕ) :
    column ξ l (List.replicate d false ++ [true]) =
      if l = List.replicate d false ++ [true] then 1 else 0 := by
  rw [column, drop_pure (by rw [aug_prod, ite_eq_right hl]) (pure hξ), prod_depth]

lemma projection_col {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (d) (j : Word Bool (d+1)) :
    let P := (TMatrix.step d (pathLi d ξ)).P.val
    liProjection d *ᵥ (matrix hξ (d+1)).P.val.col j =
      if j.val = [] then P.col 1
      else if j.val = List.replicate d false ++ [true] then - P.col 0 else 0 := by
  rw [liProjection_mulVec]
  dsimp only
  change ![-(tatePeriod ^ j.val.length * column ξ j.val (List.replicate d false ++ [true])),
      tatePeriod ^ j.val.length * column ξ j.val []] = _
  have ha : column ξ j.val [] = if j.val = [] then 1 else 0 := by
    rw [← aug_apply, column, map_mul, (traverse_straight (clear_root hξ)).aug, one_mul, aug_prod]
  rw [ha, TMatrix.step_P]
  by_cases hj : j.val = []
  · rw [ite_eq_left hj, ite_eq_left hj, hj, column]
    funext i; fin_cases i <;> simp [pathLi]
  rw [ite_eq_right hj, ite_eq_right hj, mul_zero, column_depth hξ hj]
  split
  · rename_i e
    rw [e]
    funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

lemma projection_dhom {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (d) :
    (matrix hξ (d+1)).DHom (TMatrix.step d (pathLi d ξ)) (liProjection d) := by
  refine .of_col ?_ (fun j => ?_)
  · intro i j h
    change ![(d:ℤ)+1, 0] i - (j.val.length : ℤ) ≠ 0 at h
    fin_cases i <;> simp [liProjection]
    all_goals rintro rfl; simp at h
  · rw [projection_col]
    split
    · exact TMatrix.col_mem_bet _ _
    · split
      · exact neg_mem (TMatrix.col_mem_bet _ _)
      · exact zero_mem _

lemma adjacent_one (n) (i j : Word Bool n) (h : i.val.length = j.val.length + 1) :
    (matrix .one n).unip i j = 0 := by
  rw [TMatrix.unip_apply]
  have he := column_order 1 le_rfl j.val A_order i.val (by omega)
  rw [Series.sub_apply, W_apply, ite_eq_right (fun ⟨e, _⟩ => by rw [← e] at h; omega), sub_zero] at he
  change tatePeriod ^ j.val.length * column 1 j i / _ = _
  rw [he, mul_zero, zero_div]

end LiFrame

variable [FreeLine]

lemma liProjection_dhom {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (d) :
    (liMatrix ξ (d+1)).DHom (TMatrix.step d (pathLi d ξ)) (liProjection d) where
  deg := (LiFrame.projection_dhom hξ d).deg
  mem := by rw [← LiFrame.bet_eq hξ]; exact (LiFrame.projection_dhom hξ d).mem

lemma liMatrix_adjacent (n) (i j : Word Bool n)
    (h : (liMatrix 1 n).deg i - (liMatrix 1 n).deg j = 1) :
    (liMatrix 1 n).unip i j ∈ Set.range (algebraMap ℚ ℂ) := by
  have he := TMatrix.adjacent_diff (p := liMatrix 1 n) (p' := LiFrame.matrix .one n) rfl
    (LiFrame.bet_eq .one n).symm.le i j h
  have hlen : i.val.length = j.val.length + 1 := by
    simp only [liMatrix, pathMatrix_deg] at h
    omega
  rwa [LiFrame.adjacent_one n i j hlen, sub_zero] at he

open TMatrix

variable {K : IntermediateField ℚ ℂ} {C : PairPred} {σ : ℂ →+* ℂ}

lemma OrdinaryPairs.liMatrix (ord : OrdinaryPairs K C σ) (hC : IsCorrespondence C)
    {ξ η : ℂˣ} (eξη : σ ξ = η) (h : (ξ : ℂ) ∈ K) (n) :
    C (liMatrix ξ n) (liMatrix η n) := by
  have hp : ∀ i, liPole ξ i ∈ K := by
    rintro (_|_)
    · exact K.zero_mem
    · exact K.inv_mem h
  have t := ord.tangent hC hp (x:=(0, 1)) (y:=(1, -1))
    ⟨K.zero_mem, K.one_mem⟩ ⟨K.one_mem, K.neg_mem K.one_mem⟩ n
  have e : poleMap (liPole ξ) σ = liPole η := by
    ext i; cases i <;> simp [eξη]
  simpa [PathPair, e, Endpoint.map] using t

lemma OrdinaryPairs.pathLi (ord : OrdinaryPairs K C σ) (hC : IsCorrespondence C)
    {ξ η : ℂˣ} (eξη : σ ξ = η) (h : (ξ : ℂ) ∈ K) (hξ : IsOfFinOrder ξ) (d) :
    C (step d (pathLi d ξ)) (step d (pathLi d η)) := by
  have e : Units.map σ.toMonoidHom ξ = η := Units.ext eξη
  have hη : IsOfFinOrder η := e ▸ (Units.map σ.toMonoidHom).isOfFinOrder hξ
  exact hC.epi (ord.liMatrix hC eξη h (d+1)) (liProjection_dhom hξ d)
    (liProjection_dhom hη d) (liProjection_msurj d)

lemma liMatrix_straight {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) (n) :
    (fun w => straight (liPole ξ) w.val) ∈ (liMatrix ξ n).bet := by
  have h := (pathMatrix_mem_bet ..).mpr
    ((traverse_straight (LiFrame.clear_root hξ)).mem n)
  convert h using 1
  funext w
  rw [coeff_eq, trunc_apply _ _ w.isLe]

end OAI.NumberTheory.Transcendence.Curves
