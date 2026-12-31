module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Shear in the homogeneous sector

`shear` on the inputs (`s`-variable expands to `s+t`) has the same
effect on the multiplication tensor as acting by its transpose on
the output.

If weights are rigid against signed moves subject to binomial
tariffs, they are nearly constant: move the full mass to a single
variable and then distribute it again.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty

open Finset

variable {W : Type}

open Classical in
def pt (s : W) (k : ℕ) : W → ℕ :=
  fun j => if j = s then k else 0

lemma pt_nsmul (s : W) (k : ℕ) : k • pt s 1 = pt s k := by
  classical
  ext j
  by_cases e : j = s <;> simp [pt, e]

open Classical in
/-- Exponent omitting coordinate `s`. -/
def off (s : W) : (W → ℕ) →+ (W → ℕ) where
  toFun a j := if j = s then 0 else a j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

def moved (s t : W) (a : W → ℕ) (k : ℕ) :=
  off s a + (pt t k + pt s (a s - k))

lemma moved_add {s : W} (t : W) {a : W → ℕ} {k : ℕ} (h : k ≤ a s) :
    moved s t a k + pt s k = a + pt t k := by
  classical
  ext j
  by_cases e : j = s
  · simp [moved, off, pt, e]
    omega
  · simp [moved, off, pt, e]

variable [Fintype W] {n : ℕ} {a b : Mon W n} {s t : W} {k : ℕ}

def pureMon (s : W) (n : ℕ) : Mon W n := ⟨pt s n, by classical simp [pt]⟩

def Move (s t : W) (a b : Mon W n) (k : ℕ) : Prop :=
  b.val + pt s k = a.val + pt t k

lemma Move.src (h : s ≠ t) (m : Move s t a b k) : b.val s + k = a.val s := by
  simpa [pt, h] using congrFun m s

lemma Move.dst (h : s ≠ t) (m : Move s t a b k) : b.val t = a.val t + k := by
  simpa [pt, h.symm] using congrFun m t

lemma Move.le (h : s ≠ t) (m : Move s t a b k) : k ≤ a.val s :=
  (Nat.le_add_left ..).trans_eq (m.src h)

def shiftMon (t : W) (h : k ≤ a.val s) : Mon W n :=
  ⟨moved s t a.val k, by
    classical
    have e := congrArg (fun f => ∑ j, f j) (moved_add t h)
    simpa [sum_add_distrib, pt, a.property] using e⟩

lemma shiftMon_move (t : W) (h : k ≤ a.val s) :
    Move s t a (shiftMon t h) k :=
  moved_add t h

lemma Move.unique (m : Move s t a b k) {b'} (m' : Move s t a b' k) : b = b' :=
  Mon.ext (add_right_cancel ((show _ = _ from m).trans (Eq.symm m')))

lemma Move.unique_k (h : s ≠ t) (m : Move s t a b k) {l} (m' : Move s t a b l) : k = l :=
  Nat.add_left_cancel ((m.src h).trans (m'.src h).symm)

lemma move_zero (s t : W) (a : Mon W n) : Move s t a a 0 := by
  ext; simp [pt]

/-- Potential change when all mass at `s` is moved. -/
lemma Move.pen (h : s ≠ t) (m : Move s t a b (a.val s)) (D : ℕ → ℝ) (hz : D 0 = 0) :
    (∑ j, D (a.val j)) - ∑ j, D (b.val j) =
      D (a.val s) + D (a.val t) - D (b.val t) := by
  classical
  have ht : t ∈ univ.erase s := by simpa using h.symm
  have e : ∑ j ∈ (univ.erase s).erase t, D (a.val j) =
      ∑ j ∈ (univ.erase s).erase t, D (b.val j) := by
    refine sum_congr rfl fun j hj => congrArg D ?_
    obtain ⟨jt,hj⟩ := mem_erase.mp hj
    simpa [pt, jt, (mem_erase.mp hj).1] using (congrFun m j).symm
  have bs : b.val s = 0 := by simpa using m.src h
  rw [← sum_erase_add _ (fun j => D (a.val j)) (mem_univ s),
    ← sum_erase_add _ (fun j => D (b.val j)) (mem_univ s),
    ← sum_erase_add _ (fun j => D (a.val j)) ht,
    ← sum_erase_add _ (fun j => D (b.val j)) ht, e, bs, hz]
  ring

lemma collapse (t : W) (g : Mon W n → ℝ)
    (h : ∀ {s} {a b : Mon W n}, s ≠ t → Move s t a b (a.val s) → g a ≤ g b)
    (a : Mon W n) :
    g a ≤ g (pureMon t n) := by
  classical
  let S := univ.filter (fun b => g a ≤ g b)
  obtain ⟨b,hb,max⟩ := exists_max_image S (fun b => b.val t) ⟨a,by simp [S]⟩
  have ga := (mem_filter.mp hb).2
  have off (s) (ne : s ≠ t) : b.val s = 0 := by
    have m := shiftMon_move (a := b) (s := s) t le_rfl
    have dec := max _ (mem_filter.mpr ⟨mem_univ _, ga.trans (h ne m)⟩)
    simpa [m.dst ne] using dec
  have total := b.property
  rw [sum_eq_single t (fun s _ => off s) (by simp)] at total
  have e : pureMon t n = b := by
    ext s
    by_cases ne : s = t
    · simp [pureMon, pt, ne, total]
    · simp [pureMon, pt, ne, off s ne]
  exact e.symm ▸ ga

variable {K : Type} [Field K]

/-- Rigidity against all moves. -/
def Rigid (τ : Tariff K) (g : Mon W n → ℝ) : Prop :=
  ∀ ⦃s t a b k⦄, s ≠ t → Move s t a b k →
    τ.charge ((a.val s).choose k) ≤ ↑(g b - g a)

lemma Rigid.pure {τ : Tariff K} {g : Mon W n → ℝ} (hr : Rigid τ g)
    (t : W) (a : Mon W n) : g a ≤ g (pureMon t n) := by
  refine collapse t g (fun {s a b} h m => ?_) a
  have := hr h m
  rw [Nat.choose_self, Nat.cast_one, τ.charge_one, ← WithBot.coe_zero, WithBot.coe_le_coe] at this
  exact sub_nonneg.mp this

lemma Rigid.nearly {τ : Tariff K} {C : ℝ} {g : Mon W n → ℝ} (hr : Rigid τ g)
    (loss : Loss τ C) (t : W) (a : Mon W n) :
    g (pureMon t n) ≤ g a + C * Real.sqrt (Fintype.card W * (n : ℝ)) := by
  obtain ⟨_,hc,D,d0,dle,fee⟩ := loss
  have hz : D 0 = 0 := le_antisymm (by simpa using dle 0) (d0 0)
  let f b := g b + ∑ j, D (b.val j)
  calc
    _ ≤ f (pureMon t n) := le_add_of_nonneg_right (sum_nonneg fun _ _ => d0 _)
    _ ≤ f a := by
      rw [← neg_le_neg_iff]
      refine collapse t (fun b => -f b) (fun {s a b} h m => ?_) a
      have e := m.pen h D hz
      have rev : Move t s b a (a.val s) := Eq.symm m
      have c := WithBot.coe_le_coe.mp
        ((fee _ _ (rev.le h.symm)).trans (hr h.symm rev))
      rw [show b.val t - a.val s = a.val t by simp [m.dst h]] at c
      dsimp only [f]
      linarith
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_le_sum (fun j _ => dle (a.val j))).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      rw [Real.sqrt_mul (by positivity)]
      simpa [← Nat.cast_sum, a.property] using Real.sum_sqrt_mul_sqrt_le
        (f := fun _ => 1) (g := fun j => (a.val j : ℝ)) univ (fun _ => zero_le_one)
        (fun _ => Nat.cast_nonneg _)

open scoped BigOperators in
lemma Rigid.expect_le [Nonempty W] {τ : Tariff K} {C : ℝ} {g : Mon W n → ℝ}
    (hr : Rigid τ g) (loss : Loss τ C) (a : Mon W n) :
    (𝔼 b, g b) ≤ g a + C * Real.sqrt (Fintype.card W * (n : ℝ)) :=
  Finset.expect_le univ_nonempty fun b _ =>
    (hr.pure (Classical.arbitrary W) b).trans (hr.nearly loss _ a)

end OAI.NumberTheory.Langlands.Tensor.Penalty

namespace OAI.NumberTheory.Langlands.Tensor.Penalty

open Finset AddMonoidAlgebra Classical

variable {I W : Type} (K : Type) [Field K]

def sprout (s t : W) (a : W → ℕ) : AddMonoidAlgebra K (W → ℕ) :=
  single (off s a) 1 * (single (pt t 1) 1 + single (pt s 1) 1) ^ a s

lemma sprout_sum (s t : W) (S : Finset I) (a : I → W → ℕ) :
    sprout K s t (∑ i ∈ S, a i) = ∏ i ∈ S, sprout K s t (a i) := by
  induction S using Finset.induction_on with
  | empty => simp [sprout, one_def]
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi, ← ih, sprout, sprout, sprout, mul_mul_mul_comm _ (_ ^ _) _ _,
      single_mul_single, map_add, Pi.add_apply, pow_add, mul_one]

lemma sprout_expand (s t : W) (a : W → ℕ) :
    sprout K s t a =
      ∑ k ∈ range (a s + 1), single (moved s t a k) ((a s).choose k : K) := by
  rw [sprout, add_pow, mul_sum]
  simp only [single_pow, pt_nsmul, one_pow, natCast_def, single_mul_single, one_mul,
    add_zero, moved]

variable [Fintype W] {s t : W} {n k : ℕ} {a b : Mon W n}

lemma sprout_support {x : W → ℕ} (hx : (sprout K s t a.val).coeff x ≠ 0) :
    ∃ (b : Mon W n) (k : ℕ), b.val = x ∧ Move s t a b k := by
  rw [sprout_expand, coeff_sum, Finsupp.finsetSum_apply] at hx
  obtain ⟨k,hk,h⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_single, Finsupp.single_apply] at h
  split at h
  next e =>
    have l := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact ⟨_, k, e, shiftMon_move t l⟩
  contradiction

def shear (s t : W) (n : ℕ) : Matrix (Mon W n) (Mon W n) K :=
  Matrix.of fun a b => (sprout K s t a.val).coeff b.val

lemma shear_support (h : shear K s t n a b ≠ 0) : ∃ k, Move s t a b k := by
  obtain ⟨b',k,e,m⟩ := sprout_support K h
  obtain rfl := Mon.ext e
  exact ⟨k,m⟩

lemma shear_move (h : s ≠ t) (m : Move s t a b k) :
    shear K s t n a b = ((a.val s).choose k : K) := by
  rw [shear, Matrix.of_apply, sprout_expand, coeff_sum, Finsupp.finsetSum_apply,
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le (m.le h)))]
  · rw [coeff_single, Finsupp.single_apply, ite_eq_left]
    exact add_right_cancel ((moved_add t (m.le h)).trans (Eq.symm m))
  · intro l hl ne
    rw [coeff_single, Finsupp.single_apply, ite_eq_right]
    intro e
    have m' : Move s t a b l := by
      rw [Move, ← e, moved_add t (Nat.lt_succ_iff.mp (mem_range.mp hl))]
    exact ne (m'.unique_k h m)

lemma shear_diag (h : s ≠ t) (a : Mon W n) :
    shear K s t n a a = 1 := by
  rw [shear_move K h (move_zero ..), Nat.choose_zero_right, Nat.cast_one]

lemma shear_charge (h : s ≠ t) {τ : Tariff K} (hτ : τ.side = 0)
    (a b : Mon W n) : τ.charge (shear K s t n a b) ≤ 0 := by
  by_cases hz : shear K s t n a b = 0
  · simp [hz]
  obtain ⟨k,m⟩ := shear_support K hz
  rw [shear_move K h m]
  suffices ∀ r : ℕ, τ.charge r ≤ 0 from this _
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ]
    exact (τ.charge_add_nonarch hτ ..).trans (max_le ih τ.charge_one.le)

lemma sprout_shear (s t : W) (a : Mon W n) :
    sprout K s t a.val = ∑ b, single b.val (shear K s t n a b) := by
  ext x
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  by_cases h : ∃ b : Mon W n, b.val = x
  · obtain ⟨b,rfl⟩ := h
    rw [sum_eq_single b, ite_eq_left rfl]
    · rfl
    · exact fun b' _ ne => ite_eq_right (fun e => ne (Mon.ext e))
    · simp
  · rw [sum_eq_zero fun b _ => ite_eq_right (fun e => h ⟨b,e⟩)]
    by_contra nz
    obtain ⟨b,k,e,-⟩ := sprout_support K nz
    exact h ⟨b,e⟩

omit [Fintype W] in
lemma pi_single (S : Finset I) (u : I → W → ℕ) (c : I → K) :
    ∏ i ∈ S, single (u i) (c i) = single (∑ i ∈ S, u i) (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp [one_def]
  | @insert i S hi ih => rw [prod_insert hi, ih, single_mul_single, sum_insert hi, prod_insert hi]

variable [Fintype I] {d : I → ℕ}

def mergeMon (a : Args W d) : Mon W (∑ i, d i) where
  val := ∑ i, (a i).val
  property := by
    simp only [Finset.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (a i).property

lemma shear_cov (s t : W) (r : Mon W (∑ i, d i)) (a : Args W d) :
    (∑ o, shear K s t _ o r * mulK (o,a)) =
      ∑ b : Args W d, (∏ i, shear K s t (d i) (a i) (b i)) * mulK (r,b) := by
  rw [sum_eq_single_of_mem (mergeMon a) (mem_univ _)]
  · rw [show mulK (mergeMon a,a) = (1:K) from ite_eq_left rfl, mul_one]
    change (sprout K s t (∑ i, (a i).val)).coeff r.val = _
    rw [sprout_sum]
    simp_rw [sprout_shear K s t (a _)]
    rw [Fintype.prod_sum, coeff_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [pi_single, coeff_single, Finsupp.single_apply, mulK]
    by_cases h : r.val = ∑ i, (b i).val
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ ne
    have : mulK (b,a) = (0:K) := ite_eq_right fun e => ne (Mon.ext e)
    rw [this, mul_zero]

/-- A torus height separating all monomials, oriented so the shear is
lower triangular. -/
lemma shear_height (s t : W) :
    ∃ w : (W → ℕ) →+ ℝ, Function.Injective w ∧ w (pt t 1) ≤ w (pt s 1) := by
  have hr : Module.rank ℚ (W → ℚ) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real, ← Module.finrank_eq_rank]
    exact le_trans Cardinal.natCast_le_aleph0 Cardinal.aleph0_lt_continuum.le
  obtain ⟨f,hf⟩ := rank_le_iff_exists_linearMap.mp hr
  let c : (W → ℕ) →+ (W → ℚ) :=
    { toFun := fun a i => ↑(a i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hc : Function.Injective c := fun _ _ e => funext fun i =>
    Nat.cast_injective (R := ℚ) (congrFun e i)
  let w := f.toAddMonoidHom.comp c
  have hw : Function.Injective w := hf.comp hc
  rcases le_total (w (pt t 1)) (w (pt s 1)) with h|h
  · exact ⟨w,hw,h⟩
  · exact ⟨-w,neg_injective.comp hw,neg_le_neg h⟩

lemma wt_inj {w : (W → ℕ) →+ ℝ} (hi : Function.Injective w) (n : ℕ) :
    Function.Injective (fun a : Mon W n => w a.val) :=
  fun _ _ e => Mon.ext (hi e)

lemma shear_lower {w : (W → ℕ) →+ ℝ} (hw : w (pt t 1) ≤ w (pt s 1))
    (a b : Mon W n) (h : shear K s t n a b ≠ 0) :
    w b.val ≤ w a.val := by
  obtain ⟨k,m⟩ := shear_support K h
  have e := congrArg w (show _ = _ from m)
  rw [map_add, map_add, ← pt_nsmul s k, ← pt_nsmul t k, map_nsmul, map_nsmul] at e
  have l : k • w (pt t 1) ≤ k • w (pt s 1) := by gcongr
  linarith

end OAI.NumberTheory.Langlands.Tensor.Penalty
