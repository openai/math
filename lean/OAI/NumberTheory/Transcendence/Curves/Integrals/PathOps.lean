module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Affine
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Tensor

/-!
# Operations on path matrices

The dR path operations are morphisms in de Rham coordinates:
they preserve Betti structures. We include a "beacon" map.
If the target is tangential at `p i`, this marks the target by
`X i ^ N` --- a block of `N` copies of the letter `i` --- and
returns via the antipode. The resulting loop vector allows one
to read off many coordinates of the original path.

We use these operations to generate path matrices with arbitrary
endpoints from ones with ordinary distinct endpoints. We also do
this simultaneously at conjugate embeddings.
This helps generate tangent *realizations* from path motives; we do
not need to construct a new tangential bar motive functorial in the
endpoint.

First reduce to ordinary source and tangential target `i` by composition.
Then take (at level `n+1`) the joint injection
* beacon with marker length `n+1`, into a Tate-twisted ordinary loop space:
  detects words not starting with `i`, by reading the word prefixed by
  the marker (then the block can occur only in the first position);
* coproduct to level `n` tensor level `1` projected onto the
  subalphabet `{i}` on the right. This latter space already corresponds
  to an ordinary Gm path, with target shifted by the tangent vector.

Joint injectivity amounts to every word being a linear combination
of words not starting with `i` and shuffle products with the letter `i`.

See `OrdinaryPairs.tangent` and `pred_pathMatrix_tangent`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open MixedTate Matrix Groups Series Function

variable {α β : Type} {m n : ℕ}

lemma IsWordMatrix.mem_bet [Finite α] [DecidableEq α]
    {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)} (h : IsWordMatrix V P)
    (v : TWords ℂ α n) :
    v.coeff ∈ P.bet ↔ v ∈ V := by
  rw [TMatrix.mem_bet_iff_mulVec, h.mem_iff]
  simp [eq_comm]

lemma pathMatrix_mem_bet [Finite α] [DecidableEq α] [FreeLine]
    (p : α ↪ ℂ) (x y : Endpoint ℂ) (v : TWords ℂ α n) :
    v.coeff ∈ (pathMatrix p x y n).bet ↔ v ∈ PathRat p x y n :=
  (pathMatrix_spec ..).mem_bet v

lemma pathMatrix_bet_le [Finite α] [DecidableEq α] [FreeLine]
    {p : α ↪ ℂ} {x y : Endpoint ℂ} {S : Submodule ℚ (Word α n → ℂ)}
    (h : ∀ V, IsTraverse p x y V →
      (trunc (Bound.le_top _) V).coeff ∈ S) :
    (pathMatrix p x y n).bet ≤ S := by
  have hs : PathRat p x y n ≤ S.comap (coeffEquivₗ ℚ).toLinearMap :=
    PathRat.le_iff.mpr h
  exact fun {f} hf => hs ((pathMatrix_mem_bet p x y ⟨f⟩).mp hf)

namespace PathOp

lemma dot_W [Finite α] (f : TWords ℂ α n →ₗ[ℂ] ℂ) (v : TWords ℂ α n) :
    (fun w : Word α n => f (W w)) ⬝ᵥ v.coeff = f v := by
  conv_rhs => rw [← sum_W v, map_sum]
  simp [dotProduct, mul_comm]

def mulMatrix (α : Type) (n : ℕ) :
    Matrix (Word α n) (Word α n × Word α n) ℂ :=
  of fun i j => (W j.1 * W j.2 : TWords ℂ α n) i

lemma mulMatrix_mulVec [Finite α] (u v : TWords ℂ α n) :
    mulMatrix α n *ᵥ vecTensor u.coeff v.coeff = (u * v).coeff := by
  ext i
  conv_rhs =>
    rw [← sum_W u, ← sum_W v, coeff_eq, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Series.sum_apply, Series.smul_apply]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, vecTensor_apply, mulMatrix,
    mul_comm, mul_left_comm, mul_assoc]

lemma mulMatrix_msurj (α : Type) [Finite α] (n : ℕ) :
    Surjective (mulMatrix α n).mulVec := by
  intro f
  exact ⟨_, (mulMatrix_mulVec (α:=α) (n:=n) 1 ⟨f⟩).trans (by rw [one_mul])⟩

lemma mulMatrix_dhom [Finite α] [DecidableEq α] [FreeLine]
    (p : α ↪ ℂ) (x y z : Endpoint ℂ) (n : ℕ) :
    ((pathMatrix p y z n).tens (pathMatrix p x y n)).DHom
      (pathMatrix p x z n) (mulMatrix α n) := by
  refine .of_col ?_ (fun i => ?_)
  · intro i j h
    simp only [TMatrix.tens_deg, pathMatrix_deg] at h
    rw [mulMatrix, of_apply, W_mul_W, W_apply, ite_eq_right]
    rintro ⟨e, -⟩
    rw [← e, List.length_append] at h
    omega
  · rw [TMatrix.tens_col]
    let u := wordColumn (pathMatrix p y z n) i.1
    let v := wordColumn (pathMatrix p x y n) i.2
    change mulMatrix _ _ *ᵥ vecTensor u.coeff v.coeff ∈ _
    rw [mulMatrix_mulVec, pathMatrix_mem_bet]
    exact PathRat.mul_mem ((pathMatrix_spec ..).column_mem _) ((pathMatrix_spec ..).column_mem _)

def antipodeMatrix (α : Type) (n : ℕ) :
    Matrix (Word α n) (Word α n) ℂ :=
  of fun i j => antipode (W j : TWords ℂ α n) i

lemma antipodeMatrix_mulVec [Finite α] (v : TWords ℂ α n) :
    antipodeMatrix α n *ᵥ v.coeff = (antipode v).coeff := by
  ext i
  rw [coeff_eq]
  exact dot_W ((coeffₗ ℂ i).comp antipode) v

lemma antipodeMatrix_involutive (α : Type) [Finite α] (n : ℕ) :
    Involutive (antipodeMatrix α n).mulVec := by
  intro f
  let v : TWords ℂ α n := ⟨f⟩
  change _ *ᵥ _ *ᵥ v.coeff = v.coeff
  rw [antipodeMatrix_mulVec, antipodeMatrix_mulVec, antipode_antipode]

lemma antipodeMatrix_dhom [Finite α] [DecidableEq α] [FreeLine]
    (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    (pathMatrix p x y n).DHom (pathMatrix p y x n) (antipodeMatrix α n) where
  deg := by
    intro i j h
    rw [antipodeMatrix, of_apply, antipode_apply, W_apply, ite_eq_right, mul_zero]
    rintro ⟨e, -⟩
    simp [e] at h
  mem := by
    intro f
    let v : TWords ℂ α n := ⟨f⟩
    change v.coeff ∈ _ → _ *ᵥ v.coeff ∈ _
    rw [antipodeMatrix_mulVec, pathMatrix_mem_bet, pathMatrix_mem_bet]
    exact PathRat.antipode_mem

def relabelMatrix (j : β → α) (n : ℕ) :
    Matrix (Word β n) (Word α n) ℂ :=
  of fun i k => relabel j (W k : TWords ℂ α n) i

lemma relabelMatrix_mulVec [Finite α] (j : β → α) (v : TWords ℂ α n) :
    relabelMatrix j n *ᵥ v.coeff = (relabel j v).coeff := by
  ext i
  rw [coeff_eq]
  exact dot_W ((coeffₗ ℂ i).comp (relabel j).toLinearMap) v

lemma relabelMatrix_dhom [Finite α] [DecidableEq α] [Finite β] [DecidableEq β] [FreeLine]
    (j : β → α) {p : α ↪ ℂ} {q : β ↪ ℂ}
    (h : ∀ i, q i = p (j i)) (x y : Endpoint ℂ) (n : ℕ) :
    (pathMatrix p x y n).DHom (pathMatrix q x y n) (relabelMatrix j n) where
  deg := by
    intro i k hik
    rw [relabelMatrix, of_apply, relabel_apply, W_apply, ite_eq_right]
    rintro ⟨e, -⟩
    simp [e] at hik
  mem := by
    intro f
    let v : TWords ℂ α n := ⟨f⟩
    change v.coeff ∈ _ → _ *ᵥ v.coeff ∈ _
    rw [relabelMatrix_mulVec, pathMatrix_mem_bet, pathMatrix_mem_bet]
    exact fun hv => PathRat.relabel_mem hv j h

def shuffleRow (u v : List α) : TWords ℂ α n →ₗ[ℂ] ℂ where
  toFun f := shuffleSum f u v
  map_add' f g := by
    rw [← shuffleSum_add]
    exact shuffleSum_congr (fun w _ => Series.add_apply ..)
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← shuffleSum_mul_left]
    exact shuffleSum_congr (fun w _ => Series.smul_apply ..)

lemma shuffleRow_W_zero (u v t : List α) (h : u.length + v.length ≠ t.length) (n : ℕ) :
    shuffleRow u v (W t : TWords ℂ α n) = 0 := by
  classical
  rw [← shuffleSum_zero u v]
  apply shuffleSum_congr
  intro w hw
  rw [W_apply, ite_eq_right]
  rintro ⟨rfl, -⟩
  exact h (length_of_mem_shuffles hw).symm

lemma shuffleRow_trunc {V : Words ℂ α} (h : IsShuffle V) (u v : List α)
    (hn : u.length + v.length ≤ n) :
    shuffleRow u v (trunc (Bound.le_top (.fin n)) V) = V u * V v := by
  rw [← h.shuffle]
  apply shuffleSum_congr
  intro w hw
  rw [trunc_apply]
  simpa [length_of_mem_shuffles hw] using hn

def shuffleMatrix (α : Type) (n m l : ℕ) :
    Matrix (Word α m × Word α l) (Word α n) ℂ :=
  of fun i j => shuffleRow i.1 i.2 (W j : TWords ℂ α n)

lemma shuffleMatrix_mulVec [Finite α] (v : TWords ℂ α n) (m l : ℕ) (i) :
    (shuffleMatrix α n m l *ᵥ v.coeff) i = shuffleSum v i.1 i.2 :=
  dot_W (shuffleRow _ _) v

lemma dhom_of_traverse [Finite α] [DecidableEq α] [FreeLine]
    {p : α ↪ ℂ} {x y : Endpoint ℂ} {r : Type} [DecidableEq r] [Fintype r]
    {Q : TMatrix r} {f : Matrix r (Word α n) ℂ}
    (hd : ShiftHomog Q.deg (pathMatrix p x y n).deg 0 f)
    (hb : ∀ V, IsTraverse p x y V → f *ᵥ (trunc (Bound.le_top _) V).coeff ∈ Q.bet) :
    (pathMatrix p x y n).DHom Q f := by
  have h : (pathMatrix p x y n).bet ≤
      Q.bet.comap (f.mulVecLin.restrictScalars ℚ) := pathMatrix_bet_le hb
  exact ⟨hd, fun hv => h hv⟩

lemma shuffleMatrix_trunc [Finite α] {V : Words ℂ α} (h : IsShuffle V) {l : ℕ}
    (hn : m + l ≤ n) :
    shuffleMatrix α n m l *ᵥ (trunc (Bound.le_top _) V).coeff =
      vecTensor (trunc (Bound.le_top _) V).coeff (trunc (Bound.le_top _) V).coeff := by
  ext i
  rw [shuffleMatrix_mulVec, vecTensor_apply, coeff_eq, coeff_eq, trunc_apply, trunc_apply]
  · exact shuffleRow_trunc h _ _ ((add_le_add i.1.isLe i.2.isLe).trans hn)
  · exact i.2.isLe
  · exact i.1.isLe

lemma shuffleMatrix_dhom [Finite α] [DecidableEq α] [FreeLine]
    (p : α ↪ ℂ) (x y : Endpoint ℂ) {l : ℕ} (hn : m + l ≤ n) :
    (pathMatrix p x y n).DHom
      ((pathMatrix p x y m).tens (pathMatrix p x y l)) (shuffleMatrix α n m l) := by
  apply dhom_of_traverse
  · intro i j hij
    simp only [TMatrix.tens_deg, pathMatrix_deg] at hij
    rw [shuffleMatrix, of_apply, shuffleRow_W_zero]
    omega
  · intro V hV
    rw [shuffleMatrix_trunc hV.shuffle hn]
    apply TMatrix.mem_tens_bet <;> rw [pathMatrix_mem_bet] <;> exact hV.mem _

section beacon

variable [DecidableEq α] (i : α) (N : ℕ)

/-- Linearization of `g ↦ antipode g * X^N * g`. -/
def beaconRow (w : List α) : TWords ℂ α n →ₗ[ℂ] ℂ :=
  ∑ a ∈ splits w, ∑ b ∈ splits a.2,
    if b.1 = List.replicate N i then
      (-1 : ℂ) ^ a.1.length • shuffleRow a.1.reverse b.2
    else 0

lemma beaconRow_trunc {V : Words ℂ α} (h : IsShuffle V) (w : List α)
    (hn : w.length ≤ N + n) :
    beaconRow i N w (trunc (Bound.le_top (.fin n)) V) =
      (antipode V * ((X i : Words ℂ α) ^ N * V)) w := by
  rw [beaconRow, Series.mul_apply (b := .top) _ _ trivial, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Series.mul_apply (b := .top) _ _ trivial, Finset.mul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [antipode_apply, X_pow, W_apply]
  by_cases he : b.1 = List.replicate N i
  · rw [ite_eq_left he, ite_eq_left ⟨he.symm, trivial⟩, LinearMap.smul_apply, shuffleRow_trunc h,
      smul_eq_mul, one_mul, _root_.mul_assoc]
    have hb' := split_lengths hb
    rw [he, List.length_replicate] at hb'
    rw [← split_lengths ha] at hn
    rw [List.length_reverse]
    omega
  · rw [ite_eq_right he, ite_eq_right (fun h => he h.1.symm), LinearMap.zero_apply, zero_mul, mul_zero]

lemma beaconRow_W_zero (w t : List α) (h : w.length ≠ N + t.length) (n : ℕ) :
    beaconRow i N w (W t : TWords ℂ α n) = 0 := by
  rw [beaconRow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun b hb => ?_)
  split
  · rename_i he
    rw [LinearMap.smul_apply, shuffleRow_W_zero, smul_zero]
    rw [← split_lengths ha, ← split_lengths hb, he, List.length_replicate] at h
    rw [List.length_reverse]
    omega
  · rfl

omit [DecidableEq α] in
private lemma marker (w : List α) (hn : w.length ≤ N) (hh : w.head? ≠ some i)
    (u v : List α) (h : u ++ (List.replicate N i ++ v) = List.replicate N i ++ w) :
    u = [] := by
  by_contra hu
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hl
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  have h₁ : u.length ≤ N := by omega
  have h₂ : N - u.length < N := by omega
  have he := congrArg (fun l => l[N]?) h
  rw [List.getElem?_append_right h₁, List.getElem?_append_left
      (by rw [List.length_replicate]; exact h₂),
    List.getElem?_replicate, ite_eq_left h₂, List.getElem?_append_right
      (by rw [List.length_replicate]), List.length_replicate, Nat.sub_self,
    ← List.head?_eq_getElem?] at he
  exact hh he.symm

lemma beaconRow_read (w : List α) (hn : w.length ≤ N) (hh : w.head? ≠ some i)
    (v : TWords ℂ α n) :
    beaconRow i N (List.replicate N i ++ w) v = v w := by
  rw [beaconRow, Finset.sum_eq_single_of_mem ([], List.replicate N i ++ w) (by exact mem_splits.mpr rfl)]
  · dsimp only
    rw [Finset.sum_eq_single_of_mem (List.replicate N i, w) (by exact mem_splits.mpr rfl)]
    · simp [shuffleRow]
    · rintro ⟨s, t⟩ h hne
      rw [ite_eq_right]
      rintro (rfl : s = _)
      exact hne (Prod.ext rfl (List.append_cancel_left (mem_splits.mp h)))
  · rintro ⟨s, t⟩ h hne
    simp only [mem_splits] at h
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ h'
    rw [ite_eq_right]
    rintro (rfl : a = _)
    simp only [mem_splits] at h'
    have := marker i N w hn hh s b (h' ▸ h)
    subst s
    exact hne (Prod.ext rfl h)

def beacon (n : ℕ) : Matrix (Word α (N+n)) (Word α n) ℂ :=
  of fun j k => beaconRow i N j (W k : TWords ℂ α n)

variable [Finite α]

lemma beacon_mulVec (v : TWords ℂ α n) (j) :
    (beacon i N n *ᵥ v.coeff) j = beaconRow i N j v :=
  dot_W _ _

lemma beacon_ker {v : TWords ℂ α n}
    (h : beacon i N n *ᵥ v.coeff = 0) (w : List α) (hn : w.length ≤ N)
    (hh : w.head? ≠ some i) : v w = 0 := by
  by_cases hle : w.length ≤ n
  · have hw : (List.replicate N i ++ w).length ≤ N+n := by simpa
    rw [← beaconRow_read i N w hn hh, ← beacon_mulVec i N v ⟨_, hw⟩, h]
    rfl
  · exact apply_of_length_gt _ (not_le.mp hle)

lemma beacon_trunc {V : Words ℂ α} (h : IsShuffle V) (n) :
    beacon i N n *ᵥ (trunc (Bound.le_top _) V).coeff =
    (trunc (Bound.le_top _) (antipode V * ((X i : Words ℂ α) ^ N * V))).coeff := by
  ext j
  rw [beacon_mulVec, beaconRow_trunc i N h _ j.isLe, coeff_eq, trunc_apply _ _ j.isLe]

lemma beacon_dhom [FreeLine] {p : α ↪ ℂ} (x y : Endpoint ℂ)
    (hy : y.1 = p i) (n) :
    (pathMatrix p x y n).DHom ((pathMatrix p x x (N+n)).twist (-N)) (beacon i N n) := by
  apply dhom_of_traverse
  · intro j k h
    simp only [TMatrix.twist_deg, pathMatrix_deg] at h
    exact beaconRow_W_zero _ _ _ _ (by omega) _
  · intro V hv
    rw [beacon_trunc i N hv.shuffle, TMatrix.mem_twist_bet,
      _root_.zpow_neg, zpow_natCast, inv_inv, map_mul, map_mul, map_pow, trunc_X]
    suffices tatePeriod ^ N •
        (trunc (Bound.le_top _) (antipode V) *
          ((X i : TWords ℂ α (N+n)) ^ N * trunc (Bound.le_top _) V))
        ∈ PathRat p x x (N+n) from (pathMatrix_mem_bet ..).mpr this
    rw [← mul_smul_comm, ← smul_mul_assoc, ← smul_pow]
    have hi : tatePeriod • X i ∈ PathRat.loops p y (N+n) :=
      PathRat.inertia_mem p y _ i hy
    exact PathRat.mul_mem (hv.antipode.mem _) (PathRat.mul_mem
      ((PathRat.loops p y _).pow_mem hi N) (hv.mem _))

end beacon

private lemma prefix_ext (i : α) (k : ℕ) (f : List α → ℂ)
    (hz : ∀ w : List α, w.head? ≠ some i → f w = 0)
    (hs : ∀ w, shuffleSum f w [i] + k * f (i :: w) = 0)
    (w : List α) : f w = 0 := by
  induction w generalizing k f with
  | nil => exact hz _ (by simp)
  | cons a w ih =>
    by_cases ha : a = i
    · subst a
      have hne : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      apply ih (k+1) (fun u => f (i :: u))
      · intro u hu
        have he : shuffleSum f u [i] = f (i :: u) := by
          cases u with
          | nil => simp
          | cons b v =>
            rw [shuffleSum_cons_cons, shuffleSum_nil_right]
            simp [show (fun r => f (b :: r)) = fun _ => 0 from funext fun r => hz _ hu]
        exact (mul_eq_zero.mp (show ((k:ℂ)+1)*f (i :: u) = 0 by
          rw [_root_.add_mul, one_mul, add_comm]
          simpa only [he] using hs u)).resolve_left hne
      · intro u
        have h := hs (i :: u)
        rw [shuffleSum_cons_cons, shuffleSum_nil_right] at h
        rw [Nat.cast_add, Nat.cast_one, _root_.add_mul, one_mul]
        linear_combination h
    · exact hz _ (by simpa)

open scoped Kronecker

variable [Finite α] [DecidableEq α] (i : α) (n : ℕ)

private def residual :
    Matrix (Word α n × Word Unit 1) (Word α (n+1)) ℂ :=
  ((1 : Matrix (Word α n) (Word α n) ℂ) ⊗ₖ relabelMatrix (fun _ => i) 1)
    * shuffleMatrix α (n+1) n 1

private lemma residual_dhom [FreeLine] {p : α ↪ ℂ} {q : Unit ↪ ℂ} (hq : q () = p i)
    (x y : Endpoint ℂ) :
    (pathMatrix p x y (n+1)).DHom
      ((pathMatrix p x y n).tens (pathMatrix q x y 1)) (residual i n) :=
  (TMatrix.DHom.tens (.id _) (relabelMatrix_dhom _ (fun _ => hq) ..)).comp
    (shuffleMatrix_dhom p x y le_rfl)

private lemma tens_relabel (w : Word α n) (z : Word α n × Word α 1 → ℂ) :
    (((1 : Matrix (Word α n) (Word α n) ℂ) ⊗ₖ relabelMatrix (fun _ : Unit => i) 1)
      *ᵥ z) (w, ⟨[()], le_rfl⟩) =
      z (w, ⟨[i], le_rfl⟩) := by
  induction z using vecTensor_induction with
  | tmul x y =>
    rw [kronecker_mulVec_vecTensor, one_mulVec, vecTensor_apply, vecTensor_apply]
    congr 1
    let v : TWords ℂ α 1 := ⟨y⟩
    change (_ *ᵥ v.coeff) _ = v.coeff _
    rw [relabelMatrix_mulVec, coeff_eq, coeff_eq, relabel_apply]
    rfl
  | add u v hu hv => rw [mulVec_add, Pi.add_apply, hu, hv]; rfl

private lemma joint (z : Word α (n+1) → ℂ)
    (hb : beacon i (n+1) (n+1) *ᵥ z = 0)
    (hr : residual i n *ᵥ z = 0) :
    z = 0 := by
  let v : TWords ℂ α (n+1) := ⟨z⟩
  funext w
  change v.coeff w = 0
  rw [coeff_eq]
  apply prefix_ext i 0 v
  · intro u hu
    rcases le_or_gt u.length (n+1) with h|h
    · exact beacon_ker i (n+1) hb _ h hu
    · exact apply_of_length_gt _ h
  · intro u
    rw [Nat.cast_zero, zero_mul, add_zero]
    rcases le_or_gt u.length n with h|h
    · have hx := congrFun hr (⟨u, h⟩, ⟨[()], le_rfl⟩)
      change (residual i n *ᵥ v.coeff) _ = 0 at hx
      rw [residual, ← mulVec_mulVec, tens_relabel, shuffleMatrix_mulVec] at hx
      exact hx
    · rw [← shuffleSum_zero u [i]]
      apply shuffleSum_congr
      intro t ht
      exact apply_of_length_gt _ (by simpa [length_of_mem_shuffles ht])

end PathOp

lemma IsTraverse.gm_unit {p : Unit ↪ ℂ} {x y : Endpoint ℂ}
    (hy : y.1 = p ()) (h : x.1 = y.1 + y.2) :
    IsTraverse p x y 1 := by
  obtain ⟨V, hV⟩ := IsTraverse.exists_traverse p x y
  have he := hV.exp_single ()
  rw [← hy, Endpoint.gap_eq, Endpoint.gap_ne _ (by simp [h]), h,
    add_sub_cancel_left, div_self y.2.ne_zero] at he
  let W := exp ((- V [()]) • Tangent.residue p y.1)
  have hW : IsTraverse p y y W :=
    IsTraverse.change_direction p y y rfl _ (by rw [Complex.exp_neg, he, inv_one, one_mul])
  have hz : (W * V) [()] = 0 := by
    rw [mul_singleton, hW.aug, hV.aug]
    simp [W, Tangent.residue_singleton, hy]
  have hT := hW.mul hV
  suffices W * V = 1 by rwa [← this]
  ext w
  by_cases hw : w = []
  · subst w; simpa [aug_apply] using hT.aug
  · have hw' : w = List.replicate w.length () := List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
    rw [Series.one_apply, ite_eq_right hw, hw']
    have hs := hT.shuffle.factorial_mul_replicate () w.length
    rw [hz, zero_pow (by simpa), mul_eq_zero] at hs
    exact hs.resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)

variable [Finite α] [DecidableEq α]

lemma pathMatrix_unit_dhom [FreeLine] {p : α ↪ ℂ} {x y : Endpoint ℂ}
    (h : IsTraverse p x y 1) (z : Endpoint ℂ) (n) :
    (pathMatrix p z x n).DHom (pathMatrix p z y n) 1 := by
  refine .one rfl ?_
  intro f
  let v : TWords ℂ α n := ⟨f⟩
  change v.coeff ∈ _ → v.coeff ∈ _
  rw [pathMatrix_mem_bet, pathMatrix_mem_bet]
  intro hv
  simpa using PathRat.mul_mem (h.mem n) hv

/-! ## Generating all endpoints from distinct ordinary pairs -/

open TMatrix PathOp

abbrev Endpoint.Over (x : Endpoint ℂ) (K : IntermediateField ℚ ℂ) :=
  x.1 ∈ K ∧ (x.2 : ℂ) ∈ K

abbrev PathPair (C : PairPred) (σ : ℂ →+* ℂ) (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :=
  C (pathMatrix p x y n)
    (pathMatrix (poleMap p σ) (Endpoint.map σ x) (Endpoint.map σ y) n)

def OrdinaryPairs (K : IntermediateField ℚ ℂ) (C : PairPred) (σ : ℂ →+* ℂ) : Prop :=
  ∀ {a : Type} [Finite a] [DecidableEq a] (p : a ↪ ℂ) (x y : Endpoint ℂ),
    (∀ i, p i ∈ K) → x.Over K → y.Over K →
    x.1 ∈ poleDomain p → y.1 ∈ poleDomain p → x.1 ≠ y.1 →
    ∀ n, PathPair C σ p x y n

variable [FreeLine] {K : IntermediateField ℚ ℂ} {C : PairPred} {σ : ℂ →+* ℂ}

lemma PathPair.symm (hC : IsCorrespondence C) {p : α ↪ ℂ} {x y : Endpoint ℂ}
    (h : PathPair C σ p x y n) : PathPair C σ p y x n :=
  hC.epi h (antipodeMatrix_dhom ..) (antipodeMatrix_dhom ..)
    (antipodeMatrix_involutive α n).surjective

lemma PathPair.trans (hC : IsCorrespondence C) {p : α ↪ ℂ} {x y z : Endpoint ℂ}
    (h : PathPair C σ p x y n) (g : PathPair C σ p y z n) : PathPair C σ p x z n :=
  hC.epi (hC.tens g h) (mulMatrix_dhom ..) (mulMatrix_dhom ..) (mulMatrix_msurj α n)

namespace OrdinaryPairs

variable (ord : OrdinaryPairs K C σ) (hC : IsCorrespondence C)

omit [FreeLine] [DecidableEq α] in
private lemma fresh (K : IntermediateField ℚ ℂ) (p : α ↪ ℂ) (x y : Endpoint ℂ) :
    ∃ z : Endpoint ℂ, z.Over K ∧ z.1 ∈ poleDomain p ∧ z.1 ≠ x.1 ∧ z.1 ≠ y.1 := by
  have hinf : (K : Set ℂ).Infinite := Set.infinite_coe_iff.mp (inferInstanceAs (Infinite K))
  obtain ⟨z, hz, h⟩ := hinf.exists_notMem_finite (((Set.finite_range p).insert y.1).insert x.1)
  simp only [Set.mem_insert_iff, not_or] at h
  exact ⟨⟨z, 1⟩, ⟨hz, K.one_mem⟩, h.2.2, h.1, h.2.1⟩

include ord hC

variable {p : α ↪ ℂ} {x y : Endpoint ℂ}

lemma ordinary (hp : ∀ i, p i ∈ K) (hx : x.Over K) (hy : y.Over K)
    (hx' : x.1 ∈ poleDomain p) (hy' : y.1 ∈ poleDomain p) (n) :
    PathPair C σ p x y n := by
  obtain ⟨z, hz, hz', hne⟩ := fresh K p x y
  exact PathPair.trans hC
    (ord p x z hp hx hz hx' hz' hne.1.symm n)
    (ord p z y hp hz hy hz' hy' hne.2 n)

private lemma gm {q : Unit ↪ ℂ} (hx : x.Over K) (hy : y.Over K)
    (hx' : x.1 ∈ poleDomain q) (hy' : y.1 = q ()) (n) :
    PathPair C σ q x y n := by
  let z : Endpoint ℂ := (y.1 + y.2, 1)
  have hz : z.Over K := ⟨K.add_mem hy.1 hy.2, K.one_mem⟩
  have hz' : z.1 ∈ poleDomain q :=
    (mem_poleDomain ..).mpr (by rintro ⟨⟩; simp [z, hy'])
  have pair : PathPair C σ q x z n :=
    ord.ordinary hC (by rintro ⟨⟩; rw [← hy']; exact hy.1) hx hz hx' hz' n
  apply hC.epi pair
    (pathMatrix_unit_dhom (.gm_unit hy' rfl) ..)
    (pathMatrix_unit_dhom (.gm_unit (by simp [hy']) (by simp [z])) ..)
  exact fun w => ⟨w, one_mulVec _⟩

omit [FreeLine] ord hC in
private lemma beacon_zero_inj (i : α) :
    Injective (beacon i 0 0).mulVec := by
  intro u v h
  rw [← sub_eq_zero, ← mulVec_sub] at h
  apply sub_eq_zero.mp
  let g : TWords ℂ α 0 := ⟨u-v⟩
  funext w
  change g.coeff w = 0
  rw [coeff_eq]
  have hw := w.isLe
  have he : w.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  exact beacon_ker i 0 h _ hw (by simp [he])

lemma target (hp : ∀ i, p i ∈ K) (hx : x.Over K) (hy : y.Over K)
    (hx' : x.1 ∈ poleDomain p) (n) :
    PathPair C σ p x y n := by
  by_cases hy' : y.1 ∈ poleDomain p
  · exact ord.ordinary hC hp hx hy hx' hy' n
  rw [mem_poleDomain] at hy'
  push Not at hy'
  obtain ⟨i, hi⟩ := hy'
  have hi' : (Endpoint.map σ y).1 = poleMap p σ i := by simp [hi]
  have loop (d) := ord.ordinary hC hp hx hx hx' hx' d
  have twist (d : ℕ) : C (tate (-d)) (tate (-d)) := by
    have ht : C (tate d) (tate d) :=
      hC.tate_max (loop d) rfl d ⟨List.replicate d i, by simp⟩ (by simp)
        (by intro w; simp)
    simpa only [dual_tate] using hC.dual ht
  induction n with
  | zero =>
    exact hC.mono (hC.twist (loop _) (twist 0))
      (beacon_dhom i 0 _ _ hi 0) (beacon_dhom i 0 _ _ hi' 0) (beacon_zero_inj i)
  | succ n ih =>
    let q : Unit ↪ ℂ := ⟨fun _ => p i, fun _ _ _ => rfl⟩
    have hqx : x.1 ∈ poleDomain q :=
      (mem_poleDomain ..).mpr fun _ => (mem_poleDomain ..).mp hx' i
    exact hC.joint_mono
      (hC.twist (loop _) (twist (n+1)))
      (hC.tens ih (ord.gm hC hx hy hqx hi 1))
      (beacon_dhom i (n+1) _ _ hi _) (beacon_dhom i (n+1) _ _ hi' _)
      (residual_dhom i n rfl _ _) (residual_dhom i n rfl _ _)
      (joint i n)

/-- Any simultaneous class of path matrices at distinct ordinary endpoints closed
under taking direct sum, tensor, dual, simultaneous subobjects and quotients contains
the whole class including tangential endpoints. -/
lemma tangent (hp : ∀ i, p i ∈ K) (hx : x.Over K) (hy : y.Over K) (n) :
    PathPair C σ p x y n := by
  obtain ⟨z, hz, hz', -⟩ := fresh K p x y
  exact PathPair.trans hC
    (PathPair.symm hC (ord.target hC hp hz hx hz' n))
    (ord.target hC hp hz hy hz' n)

end OrdinaryPairs

lemma pred_pathMatrix_tangent {P : RSys.Pred qbar HT} (hP : P.TensorClosed)
    (ord : ∀ {a : Type} [Finite a] [DecidableEq a] (p : a ↪ ℂ) (x y : Endpoint ℂ),
      (∀ i, p i ∈ K) → x.Over K → y.Over K →
      x.1 ∈ poleDomain p → y.1 ∈ poleDomain p → x.1 ≠ y.1 →
      ∀ n, P (pathMatrix p x y n).toSys)
    {p : α ↪ ℂ} {x y : Endpoint ℂ}
    (hp : ∀ i, p i ∈ K) (hx : x.Over K) (hy : y.Over K) (n) :
    P (pathMatrix p x y n).toSys :=
  OrdinaryPairs.tangent (σ := RingHom.id ℂ) (by exact @ord) (correspondence_fst hP) hp hx hy n

lemma pathMatrix_isPathMatrix {p : α ↪ ℂ} {x y : Endpoint ℂ}
    (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) (n) :
    IsPathMatrix p ⟨_, hx⟩ ⟨_, hy⟩ n (pathMatrix p x y n) := by
  unfold IsPathMatrix
  rw [← PathRat.ordinary hx hy]
  exact pathMatrix_spec ..

end OAI.NumberTheory.Transcendence.Curves
