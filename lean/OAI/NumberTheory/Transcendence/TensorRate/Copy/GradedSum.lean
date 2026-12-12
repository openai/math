module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.VolumeBound
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Signs
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Divisibility

/-!
# Tensor sums with a prescribed radix

The rows control archimedean errors and the cells control divisibility.
For tensor powers, group cells by word type and apply the Kraft inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset Filter
open scoped Classical

variable {K X R I : Type} [RCLike K]

/-- Radix d case uses d-adic grade.
For absolute-only, use the trivial grade. -/
def Grade (m : Mode) (n : ℤ) (x : K) : Prop :=
  match m with
  | none => 0 < n → x = 0
  | some d => Grid d n x

namespace Grade

variable {m : Mode} {n : ℤ} {x : K}

lemma weaken (h : Grade m n x) (hm : Valid m) {j} (hj : j ≤ n) :
    Grade m j x := by
  cases m
  · exact fun g => h (g.trans_le hj)
  · exact Grid.weaken h hm hj

lemma sum {s : Finset I} {x : I → K} (h : ∀ i ∈ s, Grade m n (x i)) :
    Grade m n (∑ i ∈ s, x i) := by
  cases m
  · exact fun g => sum_eq_zero fun i hi => h i hi g
  · exact Grid.sum h

lemma prod {s : Finset I} {x : I → K} {j : I → ℤ}
    (hm : Valid m) (h : ∀ i ∈ s, Grade m (j i) (x i)) :
    Grade m (∑ i ∈ s, j i) (∏ i ∈ s, x i) := by
  cases m
  · intro pos
    obtain ⟨i,hi,e⟩ : ∃ i ∈ s, 0 < j i := by
      by_contra! he
      exact not_le.mpr pos (sum_nonpos he)
    exact prod_eq_zero hi (h i hi e)
  · exact Grid.prod hm h

end Grade

/-- Table with cells indexed by i. -/
structure GradedSum (I R X K : Type) where
  row : I → R
  /-- Archimedean decay budget, by row. -/
  a : R → ℝ
  /-- Arithmetic divisibility grade of a cell. -/
  d : I → ℤ
  /-- Contribution. -/
  val : I → X → K

namespace GradedSum

variable (t : GradedSum I R X K)

def level (i : I) := t.a (t.row i)

def rowSum [Fintype I] (r : R) : X → K :=
  ∑ i : {i // t.row i = r}, t.val i

structure Validates [Fintype I] [Fintype R] (m : Mode) (B : ℕ) (y : X → K) : Prop where
  radix : Valid m
  total : ∑ i, t.val i = y
  low : ∑ r, 2^(t.a r) * fro (t.rowSum r) ≤ fro y
  bottom (i) : -(B:ℤ) ≤ t.d i
  high (i x) : Grade m (t.d i) (t.val i x)

def power (J : Type) [Fintype J] : GradedSum (J → I) (J → R) (J → X) K where
  row i j := t.row (i j)
  a r := ∑ j, t.a (r j)
  d i := ∑ j, t.d (i j)
  val i := tpi fun j => t.val (i j)

variable {J : Type} [Fintype I]

/-- Grouping a tensor power sum by the type of each letter. -/
lemma fiber_power [Fintype J] [DecidableEq J] [DecidableEq R] [DecidableEq (J → R)]
    (label : I → R) (x : I → X → K) (r : J → R) :
    ∑ i : {i : J → I // (fun j => label (i j)) = r}, tpi (fun j => x (i.1 j)) =
      tpi (fun j => ∑ i : {i // label i = r j}, x i) := by
  let e : {i : J → I // (fun j => label (i j)) = r} ≃ ∀ j, {i // label i = r j} :=
    { toFun := fun i j => ⟨i.1 j, congrFun i.2 j⟩
      invFun := fun s => ⟨fun j => (s j).1, funext fun j => (s j).2⟩ }
  ext u
  simp only [Finset.sum_apply,tpi_apply]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma row_power [Fintype J] [DecidableEq J] (r : J → R) :
    (t.power J).rowSum r = tpi (fun j => t.rowSum (r j)) :=
  @fiber_power _ _ _ _ _ _ _ _ _ (@Classical.typeDecidableEq _) (@Classical.typeDecidableEq _)
    t.row t.val r

variable [Fintype R]
variable {t} {m : Mode} {y : X → K} {B : ℕ}

lemma Validates.power [Fintype X] (h : t.Validates m B y)
    (J : Type) [Fintype J] [DecidableEq J] :
    (t.power J).Validates m (B * Fintype.card J) (tpi fun _ => y) where
  radix := h.radix
  total := by
    funext u
    simp only [Finset.sum_apply,GradedSum.power,tpi_apply,← h.total]
    exact (Fintype.prod_sum fun j i => t.val i (u j)).symm
  low := calc
    _ = ∏ _j : J, ∑ r, 2 ^ (t.a r) * fro (t.rowSum r) := by
      simp only [row_power,fro_pi]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [prod_mul_distrib,← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
      rfl
    _ ≤ _ := by
      rw [fro_pi]
      exact Finset.prod_le_prod₀
        (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (fro_nonneg _))
        (fun _ _ => h.low)
  bottom i := by
    simpa [mul_comm,GradedSum.power] using sum_le_sum (s := univ) (fun j _ => h.bottom (i j))
  high i u := Grade.prod h.radix (fun j _ => h.high (i j) (u j))

def keep (t : GradedSum I R X K) (q : ℝ) (i : I) : X → K :=
  if t.level i < q ∧ (t.d i : ℝ) < q then t.val i else 0

def cut (t : GradedSum I R X K) (q : ℝ) : X → K :=
  ∑ i, t.keep q i

lemma Validates.tight [Fintype X] (h : t.Validates m B y) (q : ℝ) (hq : 0 < q) :
    Tight m q B y (t.cut q) := by
  let low i := if t.level i < q then 0 else t.val i
  refine ⟨∑ i, low i, ?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv,
      le_div_iff₀ (by positivity),← Fintype.sum_fiberwise t.row]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (fro_sum ..) (by positivity)
      _ ≤ _ := ?_
    apply le_trans _ h.low
    rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    have e (i : {i // t.row i = r}) : low i = if t.a r < q then 0 else t.val i := by
      simp only [low,level,i.2]
    simp only [e]
    by_cases hr : t.a r < q
    · simp [hr,fro_norm]
      positivity
    · simp only [hr,↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_of_not_gt hr)) (fro_nonneg _)
  have rem (x) : Grade m ⌈q⌉ ((y - t.cut q - ∑ i, low i) x) := by
    rw [← h.total, cut,← sum_sub_distrib,← sum_sub_distrib,Finset.sum_apply]
    refine Grade.sum fun i _ => ?_
    by_cases e : (t.d i : ℝ) < q
    · have : (t.val i - t.keep q i - low i) x = 0 := by
        by_cases e' : t.level i < q <;> simp [keep,low,e,e']
      rw [this]
      cases m
      · exact fun _ => rfl
      · exact Grid.zero
    by_cases e' : t.level i < q
    · simp only [keep,low,e,e',and_false,↓reduceIte,sub_zero]
      exact (h.high i x).weaken h.radix (Int.ceil_le.mpr (le_of_not_gt e))
    simp only [keep,low,e,e',and_false,↓reduceIte,sub_zero,sub_self,Pi.zero_apply]
    cases m
    · exact fun _ => rfl
    · exact Grid.zero
  cases m
  · exact sub_eq_zero.mp (funext fun x => rem x (Int.ceil_pos.mpr hq))
  · refine ⟨fun x => ?_,rem⟩
    rw [Finset.sum_apply]
    refine Grid.sum fun i _ => ?_
    unfold low
    split
    · exact Grid.zero
    · exact (h.high i x).weaken h.radix (h.bottom i)

end GradedSum

/-! ## Pricing powers -/

namespace GradedSum

variable [Fintype I]

def Kraft (l : I → ℝ) := ∑ i, (2:ℝ)^(-l i) ≤ 1

lemma Kraft.nonneg {l : I → ℝ} (h : Kraft l) (i) : 0 ≤ l i :=
  le_of_not_gt fun he =>
    not_le.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (neg_pos.mpr he)) <|
    le_trans (single_le_sum (f := fun j => (2:ℝ)^(-l j)) (fun j _ => by positivity)
      (mem_univ i)) h

/-- Affine budget. -/
def affineBudget (t : GradedSum I R X K) (u v c : ℝ) (i : I) :=
  c + u * t.level i + v * (t.d i : ℝ)

variable [Finite X] {E : Type} {p : Price K E} {t : GradedSum I R X K}
  {u v : ℝ}

abbrev flattenIndex (J I : Type) (n : ℕ) (g : J → Fin n → I) :=
  fun j => wordType (g j)

lemma column {s : Finset E} {L : Layout E X} (hL : L.supp ⊆ s)
    {l : I → ℝ} (hl : Kraft l) {c : ℝ}
    (h : ∀ i, Fits p (tensorObj L (t.val i)) (t.affineBudget u v c i - wid p s * l i))
    {n : ℕ} (f : Fin n → I) :
    Fits p (tensorObj (L.pow n)
      (∑ i : {i : Fin n → I // wordType i = wordType f}, (t.power (Fin n)).val i))
      (∑ j, t.affineBudget u v c (f j)) := by
  apply Fits.mono (Fits.sum (c := ∑ j, (t.affineBudget u v c (f j) - wid p s * l (f j))) ?_
    ((L.supp_pow n).trans hL))
  · rw [sum_sub_distrib, ←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f l hl) (wid_nonneg p s)]
  intro i
  obtain ⟨e,he⟩ := perm_of_wordType_eq i.2
  unfold Layout.pow power
  rw [tensorObj_pi]
  refine (Fits.prod (fun j => h (i.1 j))).mono (le_of_eq ?_)
  exact Fintype.sum_equiv e _ _ fun j => by rw [he]

abbrev indexedPower (t : GradedSum I R X K) (J : Type) [Fintype J] (n : ℕ) :=
  (t.power (Fin n)).power J

variable {J : Type} [Fintype J] {n : ℕ}

omit [Fintype I] [Finite X] in
lemma same {f g : J → Fin n → I} (eq : flattenIndex J I n f = flattenIndex J I n g) :
    (t.indexedPower J n).level f = (t.indexedPower J n).level g ∧
    (t.indexedPower J n).d f = (t.indexedPower J n).d g := by
  have aux {A : Type} [AddCommMonoid A] (x : I → A) :
      ∑ j, ∑ i, x (f j i) = ∑ j, ∑ i, x (g j i) := by
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨e,he⟩ := perm_of_wordType_eq (congrFun eq j)
    exact Fintype.sum_equiv e _ _ fun i => by rw [he]
  exact ⟨aux t.level,aux t.d⟩

variable [DecidableEq J]

lemma pay_cut
    (L : J → Layout E X) (s : J → Finset E) (hL : ∀ j, (L j).supp ⊆ s j)
    (r : Finset E) (hr : ∀ j, s j ⊆ r)
    {l : I → ℝ} (hl : Kraft l) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (c : J → ℝ)
    (h : ∀ j i, Fits p (tensorObj (L j) (t.val i)) (t.affineBudget u v (c j) i - wid p (s j) * l i))
    (n : ℕ) (q : ℝ) :
    Fits p (tensorObj (Layout.pi fun j => (L j).pow n) ((t.indexedPower J n).cut q))
      ((∑ j, (n:ℝ) * c j) + (u+v)*q +
        wid p r * (Fintype.card J * bits (I → Fin (n+1)))) := by
  let T := t.indexedPower J n
  let g := flattenIndex J I n
  change Fits p (tensorObj _ (∑ f, T.keep q f)) _
  rw [← Fintype.sum_fiberwise g, ← Nat.card_eq_fintype_card, ← bits_fun]
  apply Fits.sum
  · intro a
    by_cases good : ∃ f, g f = a ∧ T.level f < q ∧ (T.d f : ℝ) < q
    · obtain ⟨f,rfl,h₁,h₂⟩ := good
      have e (i : {i // g i = g f}) : T.keep q i = T.val i := by
        obtain ⟨e₁,e₂⟩ := same (t:=t) i.2
        change T.level i = _ at e₁
        change T.d i = _ at e₂
        rw [keep,e₁,e₂,ite_eq_left ⟨h₁,h₂⟩]
      have group :
          ∑ i : {i // g i = g f}, T.val i =
          tpi (fun j => ∑ i : {i // wordType i = wordType (f j)}, (t.power (Fin n)).val i) :=
        fiber_power wordType (t.power (Fin n)).val (g f)
      simp only [e,group,tensorObj_pi]
      refine (Fits.prod (fun j => column (hL j) hl (h j) (f j))).mono ?_
      simp only [affineBudget,sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
      change _ + u * T.level f + _ ≤ _
      change (↑(∑ j, ∑ i, t.d (f j i)) : ℝ) < _ at h₂
      push_cast at h₂
      linarith only [mul_le_mul_of_nonneg_left h₁.le hu, mul_le_mul_of_nonneg_left h₂.le hv]
    · have e (i : {i // g i = a}) : T.keep q i = 0 :=
        ite_eq_right fun hi => good ⟨i,i.2,hi⟩
      rw [tensorObj_zero.mpr (sum_eq_zero (fun i _ => e i))]
      exact fits_zero p _
  · refine (Layout.supp_pi _).trans (Set.iUnion_subset fun j => ?_)
    exact ((L j).supp_pow n).trans ((hL j).trans (hr j))

end GradedSum
end OAI.NumberTheory.Transcendence.TensorRate.Copy
