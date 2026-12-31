module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Inside

/-!
# Triple of tiny transposition boxes for P8 slot fusion

These sequences will be fed to finite fusion, and the arrows out of their Q's
will be pieced together using the interleaving relation on composable pairs
of transitions. Thus we use three boxes, small relative mass error. Compare the
tiny boxes for P8 fusion; here price control is intrinsic to emitter tape laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

variable {t : Terrain} {L : ℝ}

/-- `Margin` in finite primal jet theory. -/
def Buffer (X D Y : t.Frame L) : Prop :=
  Y.val.band.lo ≤ D.val.band.lo + X.val.band.lo ∧
  D.val.band.hi + X.val.band.hi ≤ Y.val.band.hi ∧
  D.val.age + X.val.age / D.val.band.lower < Y.val.age

/-- `DualLe` in finite primal jet theory. -/
def Next (D E : t.Frame L) : Prop :=
  E.val.band.lo ≤ -D.val.band.hi ∧ -D.val.band.lo ≤ E.val.band.hi ∧
    D.val.age * D.val.band.upper ≤ E.val.age

/-- A sequence of tiny frames relative to a width sequence. -/
structure Tiny (t : Terrain) (L : ℝ) (u : ℕ → ℝ) where
  cell : ℕ → t.Frame L
  broad (n) : (cell n).val.mass < u n
  ratio : Tendsto (fun n => (cell n).val.mass / u n) atTop (𝓝 1)
  lo : Tendsto (fun n => (cell n).val.band.lo) atTop (𝓝 0)
  hi : Tendsto (fun n => (cell n).val.band.hi) atTop (𝓝 0)
  age : Tendsto (fun n => (cell n).val.age) atTop (𝓝 0)
  price : Tendsto (fun n => (cell n).val.age *
    Real.log (2 / (cell n).val.band.len)) atTop (𝓝 0)

namespace Tiny

variable {u : ℕ → ℝ} (D : Tiny t L u)

include D in
lemma pos (n) : 0 < u n := (D.cell n).val.mass_pos.trans (D.broad n)

lemma lower : Tendsto (fun n => (D.cell n).val.band.lower) atTop (𝓝 1) := by
  simpa only [Real.exp_zero] using! D.lo.rexp

lemma upper : Tendsto (fun n => (D.cell n).val.band.upper) atTop (𝓝 1) := by
  simpa only [Real.exp_zero] using! D.hi.rexp

lemma eventually_buffer {X Y : t.Frame L} (h : Inside X Y) :
    ∀ᶠ n in atTop, Buffer X (D.cell n) Y := by
  have h₁ := (D.lo.add_const X.val.band.lo).eventually_const_lt
    (by simpa using h.lo : Y.val.band.lo < _)
  have h₂ := (D.hi.add_const X.val.band.hi).eventually_lt_const
    (by simpa using h.hi : _ < Y.val.band.hi)
  have h₃ := (D.age.add ((tendsto_const_nhds (x := X.val.age)).div D.lower
    one_ne_zero)).eventually_lt_const (by simpa using h.age : _ < Y.val.age)
  filter_upwards [h₁, h₂, h₃] with _ h₁ h₂ h₃ using ⟨h₁.le, h₂.le, h₃⟩

private lemma exp_linear (x y : ℝ) :
    (y - x) * Real.exp x ≤ Real.exp y - Real.exp x := by
  rw [le_sub_iff_add_le, ← add_one_mul, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact Real.add_one_le_exp _

lemma moment : Tendsto (fun n => (D.cell n).val.moment / u n) atTop (𝓝 1) := by
  have hl := D.ratio.mul D.lower
  have hr := D.ratio.mul D.upper
  rw [mul_one] at hl hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun n => ?_) (fun n => ?_)
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (D.pos n).le
    rw [Box.mass, Box.moment, mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_linear _ _) (D.cell n).val.pos.le
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (D.pos n).le
    rw [Box.mass, Box.moment, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (D.cell n).val.pos.le
    let I := (D.cell n).val.band
    change Real.exp I.hi - Real.exp I.lo ≤ (I.hi - I.lo) * Real.exp I.hi
    linarith [exp_linear I.hi I.lo]

end Tiny

private lemma small_factor (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hb' : Tendsto b atTop (𝓝 0))
    (f : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n => a n * f n) atTop (𝓝 0) := by
  let a (n) := b n / (1 + |f n|)
  have hp (n) : 0 < a n := div_pos (hb n) (by positivity)
  refine ⟨a, hp, squeeze_zero (fun n => (hp n).le) (fun n => ?_) hb',
    squeeze_zero_norm (fun n => ?_) hb'⟩
  · exact div_le_self (hb n).le (le_add_of_nonneg_right (abs_nonneg _))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp n)]
    calc
      _ ≤ a n * (1 + |f n|) := by gcongr; exacts [(hp n).le, by linarith]
      _ = b n := div_mul_cancel₀ _ (by positivity)

/-- Three compatible sequences for a common width sequence tending to zero. -/
theorem tiny_triple (h : 2 * t.L ≤ L) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∃ D E F : Tiny t L u,
        (∀ n, Next (D.cell n) (E.cell n)) ∧ (∀ n, Next (E.cell n) (F.cell n)) := by
  obtain ⟨b, -, hb, ht⟩ := exists_seq_strictAnti_tendsto' t.L_pos
  have hs (n) : b n - -b n < 2 * t.L := by linarith [(hb n).2]
  let I (n) : FBand L := ⟨-b n, b n, by linarith [(hb n).1], (hs n).le.trans h⟩
  obtain ⟨a, ha, ha', ha''⟩ := small_factor b (fun n => (hb n).1) ht
    (fun n => Real.log (2 / (I n).len))
  let u (n) := a n * (I n).len
  let m (k : ℝ) (n) := Real.exp (k * b n)
  have hm (k) : Tendsto (m k) atTop (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero] using! (ht.const_mul k).rexp
  let cell (k n) : t.Frame L :=
    ⟨⟨I n, m k n * a n, mul_pos (Real.exp_pos _) (ha n)⟩, hs n⟩
  have he (k n) : (cell k n).val.mass = m k n * u n :=
    mul_assoc _ _ _
  have hp (n) : 0 < u n := mul_pos (ha n) (I n).len_pos
  let D (k : ℝ) (hk : k < 0) : Tiny t L u :=
    { cell := cell k
      broad := fun n => by
        rw [he]
        exact mul_lt_of_lt_one_left (hp n)
          (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hk (hb n).1))
      ratio := (hm k).congr (fun n => by
        rw [he, mul_div_cancel_right₀ _ (hp n).ne'])
      lo := by simpa only [neg_zero] using! ht.neg
      hi := ht
      age := by simpa only [one_mul] using! (hm k).mul ha'
      price := by
        simpa only [one_mul, ← mul_assoc] using! (hm k).mul ha'' }
  have hn {k j : ℝ} (hkj : j = k + 1) (n) : Next (cell k n) (cell j n) := by
    refine ⟨le_rfl, le_of_eq (neg_neg _), ?_⟩
    change Real.exp (k * b n) * a n * Real.exp (b n) ≤ Real.exp (j * b n) * a n
    rw [mul_right_comm, ← Real.exp_add, hkj, add_mul, one_mul]
  refine ⟨u, ?_, D (-3) (by norm_num), D (-2) (by norm_num), D (-1) (by norm_num),
    hn (by norm_num), hn (by norm_num)⟩
  simpa only [zero_mul] using! ha'.mul (ht.sub ht.neg)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
