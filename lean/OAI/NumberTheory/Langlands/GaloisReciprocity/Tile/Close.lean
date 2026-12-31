module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
import Mathlib.Data.Int.Interval

/-!
# Calculus of mesh list errors

`Close` means the difference (in mesh units) has low entropy up
to bounded imprecision. Accordingly, floor readings at mesh scale
predict each other. The natural number index k keeps track of losses
(still O(J) at fixed rank).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Real Finset

variable {Ω α β γ ι : Type} {r i j k : ℕ}

/-- Basic entropy rules used throughout. -/
class HAPI : Prop where
  mono {Ω α β : Type} (p : FinLaw Ω) (X : Ω → α) {Y : Ω → β}
    (h : ∀ x y, X x = X y → Y x = Y y) : p.entropy Y ≤ p.entropy X
  pair {Ω α β : Type} (p : FinLaw Ω) (X : Ω → α) (Y : Ω → β) :
    p.entropy (fun x => (X x, Y x)) ≤ p.entropy X + p.entropy Y
  card {Ω α : Type} (p : FinLaw Ω) {X : Ω → α} (s : Finset α) (h : ∀ x, X x ∈ s)
    {K : ℝ} (hK : #s ≤ exp K) : p.entropy X ≤ K
  pi {Ω α ι : Type} [Fintype ι] (p : FinLaw Ω) (X : ι → Ω → α) :
    p.entropy (fun x i => X i x) ≤ ∑ i, p.entropy (X i)

structure Rate (r : ℕ) where
  J : ℝ
  base : (r:ℝ) + 16 ≤ J


namespace Rate

variable (R : Rate r)

def cost (k : ℕ) := ((r:ℝ)+16)^k * R.J
def size (k : ℕ) := exp (R.cost k)

lemma base16 : 16 ≤ R.J := by linarith [R.base, Nat.cast_nonneg (α := ℝ) r]

lemma cost_zero : R.cost 0 = R.J := by simp [cost]

lemma cost_mono : Monotone R.cost := fun _ _ h =>
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α := ℝ) r]) h) (by linarith [R.base16])

lemma size_mono : Monotone R.size := fun _ _ h => exp_le_exp.mpr (R.cost_mono h)

lemma cost_J (k) : R.J ≤ R.cost k := (R.cost_zero).symm.le.trans (R.cost_mono k.zero_le)

lemma cost16 (k) : 16 ≤ R.cost k := R.base16.trans (R.cost_J k)

lemma cost_nn (k) : 0 ≤ R.cost k := by linarith [R.cost16 k]

lemma cost_succ (k) : R.cost (k+1) = ((r:ℝ)+16)*R.cost k := by
  unfold cost
  rw [pow_succ', mul_assoc]

lemma cost_step (k) : 16 * R.cost k ≤ R.cost (k+1) := by
  rw [cost_succ]
  gcongr
  · exact R.cost_nn k
  · simp

lemma size_cost (k) : R.cost k ≤ R.size k := by
  unfold size; linarith [add_one_le_exp (R.cost k)]

lemma size16 (k) : 16 ≤ R.size k := (R.cost16 k).trans (R.size_cost k)

lemma size_nn (k) : 0 ≤ R.size k := (exp_pos _).le

lemma size_one (k) : 1 ≤ R.size k := by linarith [R.size16 k]


lemma size_step (k) : R.size k * R.size k ≤ R.size (k+1) := by
  rw [size, size, ← exp_add]
  exact exp_le_exp.mpr (by linarith [R.cost_step k, R.cost_nn k])

lemma size_step' (k) : 16 * R.size k ≤ R.size (k+1) :=
  (mul_le_mul_of_nonneg_right (R.size16 k) (R.size_nn k)).trans (R.size_step k)

lemma cost_add (i j) : R.cost i + R.cost j ≤ R.cost (max i j + 1) := by
  linarith [R.cost_mono (le_max_left i j), R.cost_mono (le_max_right i j),
    R.cost_nn i, R.cost_step (max i j)]

lemma size_add (i j) : R.size i + R.size j ≤ R.size (max i j + 1) := by
  linarith [R.size_mono (le_max_left i j), R.size_mono (le_max_right i j),
    R.size_nn i, R.size_step' (max i j)]

lemma size_mul (i j) : R.size i * R.size j ≤ R.size (max i j + 1) := by
  simp only [size, ← exp_add, exp_le_exp]
  exact R.cost_add i j

lemma abs_add {a b} (ha : |a| ≤ R.size i) (hb : |b| ≤ R.size j) :
    |a+b| ≤ R.size (max i j + 1) :=
  (abs_add_le ..).trans ((add_le_add ha hb).trans (R.size_add i j))

lemma abs_mul' {a b} (ha : |a| ≤ R.size i) (hb : |b| ≤ R.size j) :
    |a*b| ≤ R.size (max i j + 1) := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (R.size_nn _)).trans (R.size_mul i j)


lemma cost_sum [Fintype ι] (hι : Fintype.card ι ≤ r+16)
    {f : ι → ℝ} (hf : ∀ t, f t ≤ R.cost k) :
    ∑ t, f t ≤ R.cost (k+1) := by
  apply (sum_le_sum (fun t _ => hf t)).trans
  rw [sum_const, nsmul_eq_mul, card_univ, cost_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (R.cost_nn _)

lemma abs_sum [Fintype ι] (hι : Fintype.card ι ≤ r+16)
    {f : ι → ℝ} (hf : ∀ t, |f t| ≤ R.size k) :
    |∑ t, f t| ≤ R.size (k+1) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun t _ => hf t)).trans
  rw [sum_const, nsmul_eq_mul, card_univ]
  apply le_trans _ (R.size_step k)
  apply mul_le_mul_of_nonneg_right _ (R.size_nn _)
  calc _ ≤ (r:ℝ)+16 := by exact_mod_cast hι
       _ ≤ _ := R.base.trans ((R.cost_J k).trans (R.size_cost k))

end Rate

variable [HAPI]

theorem HAPI.intSmall (p : FinLaw Ω) (R : Rate r) {X : Ω → ℤ}
    (h : ∀ x, |(X x : ℝ)| ≤ R.size k + 4) :
    p.entropy X ≤ R.cost (k+1) := by
  let a := ⌊R.size k + 4⌋
  refine HAPI.card p (Icc (-a) a) ?_ ?_
  · intro x
    have h' : |X x| ≤ a := Int.le_floor.mpr (by simp only [Int.cast_abs]; exact h x)
    exact mem_Icc.mpr (abs_le.mp h')

  · have ha := Int.floor_le (R.size k + 4)
    have ha' : 0 ≤ a := Int.floor_nonneg.mpr (by linarith [R.size_nn k])
    rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
    change _ ≤ R.size (k+1)
    push_cast
    linarith [R.size_step' k, R.size16 k]

lemma HAPI.via (p : FinLaw Ω) (X : Ω → α) (Y : Ω → β) {Z : Ω → γ}
    (h : ∀ x y, X x = X y → Y x = Y y → Z x = Z y) :
    p.entropy Z ≤ p.entropy X + p.entropy Y :=
  (mono p _ (fun x y hxy => h x y (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2)).trans (pair ..)

def Close (R : Rate r) (p : FinLaw Ω) (N : ℝ) (k : ℕ) (X Y : Ω → ℝ) : Prop :=
  ∃ Z : Ω → ℝ, p.entropy Z ≤ R.cost k ∧
    ∀ x, |N * (X x - Y x) - Z x| ≤ R.size k


namespace Close

variable {R : Rate r} {p : FinLaw Ω} {X Y X' Y' : Ω → ℝ} {N : ℝ}

omit [HAPI] in
lemma up (h : Close R p N i X Y) (hij : i ≤ j) : Close R p N j X Y :=
  let ⟨Z,hZ,hZ'⟩ := h
  ⟨Z,hZ.trans (R.cost_mono hij), fun x => (hZ' x).trans (R.size_mono hij)⟩

omit [HAPI] in
lemma via (h : Close R p N k X Y) {N' : ℝ}
    (heq : ∀ x, N' * (X' x - Y' x) = N * (X x - Y x)) :
    Close R p N' k X' Y' :=
  let ⟨Z,hZ,hZ'⟩ := h
  ⟨Z,hZ, fun x => by rw [heq x]; exact hZ' x⟩

omit [HAPI] in
lemma also (h : Close R p N i X Y)
    (heq : ∀ x, X' x - Y' x = X x - Y x) :
    Close R p N i X' Y' :=
  h.via fun x => by rw [heq x]

omit [HAPI] in
lemma pull (h : Close R p N k X Y) {q : FinLaw α} {f : α → Ω} (hf : q.map f = p) :
    Close R q N k (fun x => X (f x)) (fun x => Y (f x)) := by
  obtain ⟨Z,hZ,hZ'⟩ := h
  refine ⟨_,?_,fun x => hZ' (f x)⟩
  rw [FinLaw.entropy, ← q.map_map f Z, hf]
  exact hZ


lemma bound (h : ∀ x, |N * (X x - Y x)| ≤ R.size k) :
    Close R p N k X Y := by
  refine ⟨fun _ => 0, HAPI.card p {0} (by simp) ?_, fun x => by simpa using h x⟩
  simpa using R.cost_nn k

lemma refl (R : Rate r) (p : FinLaw Ω) (N) (X : Ω → ℝ) :
    Close R p N 0 X X := bound (by simp [R.size_nn])

lemma cheap {Z : Ω → α} (hZ : p.entropy Z ≤ R.cost k)
    (h : ∀ x y, Z x = Z y → X x - Y x = X y - Y y) :
    Close R p N k X Y := by
  exact ⟨fun x => N * (X x - Y x),
    (HAPI.mono p Z (fun x y hxy => congrArg (N * ·) (h x y hxy))).trans hZ,
    by simp [R.size_nn]⟩

lemma symm (h : Close R p N k X Y) : Close R p N k Y X := by
  obtain ⟨Z,hZ,hZ'⟩ := h
  refine ⟨fun x => -Z x,(HAPI.mono p Z (by simp)).trans hZ, fun x => ?_⟩
  rw [show N * (Y x - X x) - -Z x = -(N * (X x - Y x) - Z x) by ring, abs_neg]
  exact hZ' x

lemma add (h : Close R p N i X Y) (h' : Close R p N j X' Y') :
    Close R p N (max i j + 1) (fun x => X x + X' x) (fun x => Y x + Y' x) := by
  obtain ⟨Z,hZ,hZ'⟩ := h
  obtain ⟨W,hW,hW'⟩ := h'

  refine ⟨fun x => Z x + W x,
    (HAPI.via p Z W (fun _ _ hx hy => congrArg₂ _ hx hy)).trans
      ((add_le_add hZ hW).trans (R.cost_add i j)), fun x => ?_⟩
  convert R.abs_add (hZ' x) (hW' x) using 2
  ring

lemma trans (h : Close R p N i X Y) (h' : Close R p N j Y Y') :
    Close R p N (max i j + 1) X Y' := (h.add h').also (fun _ => by ring)

lemma sub (h : Close R p N i X Y) (h' : Close R p N j X' Y') :
    Close R p N (max i j + 1) (fun x => X x - X' x) (fun x => Y x - Y' x) :=
  (h.add h'.symm).also (fun _ => by ring)

lemma mul (h : Close R p N i X Y) {a : ℝ} (ha : |a| ≤ R.size j) :
    Close R p N (max j i + 1) (fun x => a * X x) (fun x => a * Y x) := by
  obtain ⟨Z,hZ,hZ'⟩ := h
  refine ⟨fun x => a * Z x, ?_, fun x => ?_⟩
  · exact (HAPI.mono p Z (fun _ _ hx => congrArg (a * ·) hx)).trans
      (hZ.trans (R.cost_mono (by omega)))
  · convert R.abs_mul' ha (hZ' x) using 2
    ring


lemma sum [Fintype ι] (hι : Fintype.card ι ≤ r+16) {X Y : ι → Ω → ℝ}
    (h : ∀ t, Close R p N k (X t) (Y t)) :
    Close R p N (k+1) (fun x => ∑ t, X t x) (fun x => ∑ t, Y t x) := by
  choose Z hZ hZ' using h
  refine ⟨fun x => ∑ t, Z t x, ?_, fun x => ?_⟩
  · apply le_trans _ ((HAPI.pi p Z).trans (R.cost_sum hι hZ))
    exact HAPI.mono p _ fun _ _ hxy => sum_congr rfl fun t _ => congrFun hxy t
  · rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    exact R.abs_sum hι fun t => hZ' t x

lemma floor_entropy (h : Close R p N k X Y) :
    p.entropy (fun x => ⌊N * X x⌋ - ⌊N * Y x⌋) ≤ R.cost (k+2) := by
  obtain ⟨Z,hZ,hZ'⟩ := h
  let W x := ⌊N * X x⌋ - ⌊N * Y x⌋ - ⌊Z x⌋
  apply (HAPI.via p Z W ?_).trans
  · have hW : p.entropy W ≤ R.cost (k+1) := by
      apply HAPI.intSmall
      intro x
      have f (a : ℝ) := Int.floor_eq_iff.mp (rfl : ⌊a⌋ = _)
      have := abs_le.mp (hZ' x)
      rw [abs_le]; unfold W; push_cast
      constructor <;> linarith [f (N * X x), f (N * Y x), f (Z x)]

    refine (add_le_add hZ hW).trans ?_
    simpa using R.cost_add k (k+1)
  · intro x y hxy hW
    unfold W at hW
    rwa [hxy, sub_left_inj] at hW

end Close

lemma close_fract (R : Rate r) (p : FinLaw Ω) (N : ℝ) {X : Ω → ℝ}
    (h : ∀ x, |X x| ≤ R.size k) :
    Close R p N (k+1) (fun x => Int.fract (X x)) X := by
  have he : p.entropy (fun x => ⌊X x⌋) ≤ R.cost (k+1) := by
    apply HAPI.intSmall
    intro x
    have f := Int.floor_eq_iff.mp (rfl : ⌊X x⌋ = _)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h x)]
  apply Close.cheap he
  intro x y hxy
  unfold Int.fract
  rw [hxy]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
