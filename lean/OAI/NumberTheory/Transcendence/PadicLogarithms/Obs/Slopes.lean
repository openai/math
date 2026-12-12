module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Chord

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Real Tensor Format

namespace Box

variable {f : Format} (b : Box f)

instance : NeZero b.a := ⟨b.active.ne'⟩
instance : NeZero b.i := ⟨b.inactive.ne'⟩
instance : NeZero b.h := ⟨b.spin.ne'⟩

def slopes := max 1 ⌊√b.a / f.u ^ 20⌋₊
def offsets := ⌈(b.a : ℝ) / b.slopes⌉₊
def range := b.offsets + f.n * (b.slopes - 1)

lemma slopes_pos : 0 < b.slopes := le_max_left 1 _
instance : NeZero b.slopes := ⟨b.slopes_pos.ne'⟩

lemma offsets_pos : 0 < b.offsets := by
  have := b.active
  have := b.slopes_pos
  unfold offsets
  positivity

lemma offsets_le : b.offsets ≤ b.range := Nat.le_add_right ..

lemma range_pos : 0 < b.range := b.offsets_pos.trans_le b.offsets_le
instance : NeZero b.range := ⟨b.range_pos.ne'⟩

lemma fit : b.a ≤ b.offsets * b.slopes := by
  have := b.slopes_pos
  exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < b.slopes)).mp
    (Nat.le_ceil ((b.a : ℝ) / b.slopes))

lemma pad :
    (b.range : ℝ) * b.slopes ≤ b.a * (1 + 1/f.u^30) := by
  have := f.pos
  rcases (show 1 ≤ b.slopes from b.slopes_pos).eq_or_lt with he|hm
  · have eq : b.range = b.a := by
      simp [range, offsets, ← he]
    rw [eq, ← he, Nat.cast_one, mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))
  have hs : (1:ℝ) < b.slopes := by exact_mod_cast hm
  have hs' : (b.slopes : ℝ) ≤ √b.a / f.u ^ 20 := by
    unfold slopes at *
    rw [max_eq_right ((lt_max_iff.mp hm).resolve_left (lt_irrefl _)).le]
    exact Nat.floor_le (by positivity)
  have c : (b.offsets : ℝ) * b.slopes ≤ b.a + (b.slopes : ℝ)^2 := by
    have g : 0 < (b.slopes : ℝ) := zero_lt_one.trans hs
    calc
      _ ≤ ((b.a:ℝ)/b.slopes + 1) * b.slopes :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le g.le
      _ ≤ _ := by
        rw [add_mul, div_mul_cancel₀ _ g.ne']
        gcongr
        nlinarith
  unfold range
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ (b.offsets + f.n * (b.slopes : ℝ)) * b.slopes := by
      gcongr
      exact Nat.sub_le ..
    _ ≤ b.a + ((f.n:ℝ)+1) * (b.slopes : ℝ)^2 := by linarith only [c]
    _ ≤ b.a + f.u^10 * (√b.a / f.u ^ 20)^2 := by
      gcongr
      exact (show (f.n:ℝ)+1 ≤ 2*f.u by linarith [f.one, f.stations_le]).trans
        (by simpa using f.absorb f.two_le (by decide : 1 < 10))
    _ = _ := by
      rw [div_pow, sq_sqrt (by positivity)]
      field_simp

lemma log_slopes : logb 2 b.a ≤ 2 * (logb 2 b.slopes + 21 * logb 2 f.u) := by
  have := f.pos
  have := b.slopes_pos
  have := b.active
  have h : √b.a / f.u ^ 20 ≤ b.slopes * f.u := by
    have h₁ := Nat.lt_floor_add_one (√b.a / f.u ^ 20)
    have h₂ : (⌊√b.a / f.u ^ 20⌋₊ : ℝ) ≤ b.slopes := Nat.cast_le.mpr (le_max_right ..)
    have h₃ : (1:ℝ) ≤ b.slopes := by exact_mod_cast b.slopes_pos
    nlinarith [f.two_le]
  rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_succ', sqrt_le_iff] at h
  have g := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h.2
  rw [logb_pow, logb_mul (by positivity) (by positivity), logb_pow] at g
  norm_num at g
  exact g

lemma log_pad : logb 2 b.range + logb 2 b.slopes ≤ logb 2 b.a + f.tol/2 := by
  have := b.range_pos
  have := b.slopes_pos
  have := b.active
  have := f.pos
  rw [← logb_mul (by positivity) (by positivity)]
  refine (logb_le_logb_of_le (by norm_num) (by positivity) b.pad).trans ?_
  rw [logb_mul (by positivity) (by positivity)]
  gcongr
  refine (logb_small (by positivity)).trans ?_
  unfold Format.tol
  field_simp
  calc
    _ ≤ f.u ^ 2 := by nlinarith [f.two_le]
    _ ≤ _ := pow_le_pow_right₀ f.one (by decide)

/-- Rank bound for an individual correction. -/
def r := ⌊b.a * b.i * b.h / f.u ^ 500⌋₊

/-- Letters for the chord estimate. -/
def path : Chord f where
  C := Fin b.slopes × Fin b.i
  A := Fin b.range × Fin b.h
  J := Bit × Fin b.r
  size := by
    have := b.active
    have := b.inactive
    have := b.spin
    have := f.pos
    rw [bits_prod, bits_prod, bits_prod]
    simp only [bits, Nat.card_fin]
    have h := b.size
    rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)] at h
    have he : 1 / f.u ^ 500 ≤ f.tol/2 := by
      unfold Format.tol
      field_simp
      exact f.two_le.trans (le_self_pow₀ f.one (by decide))
    change _ ≤ f.base + 1/f.u^500 at h
    linarith only [h, b.log_pad, he]
  gain := by
    rw [bits_prod]
    simp only [bits, Nat.card_fin]
    have hu : 1 ≤ logb 2 f.u := by
      simpa using logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) f.two_le
    linarith only [b.log_pad, b.log_slopes, b.saving, hu, f.tol_le]
  rank := by
    have := f.pos
    simp only [Bit, Nat.card_prod, Nat.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2 * (b.a * b.i * b.h / f.u ^ 500) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ ≤ b.a * b.i * b.h / f.u ^ 100 := by
        field_simp
        linarith only [mul_le_mul_of_nonneg_left
          (f.two_le.trans (le_self_pow₀ f.one (by decide : (400:ℕ) ≠ 0)))
          (by positivity : (0:ℝ) ≤ b.a * b.i * b.h)]
      _ ≤ b.range * b.slopes * b.i * b.h / f.u ^ 100 := by
        gcongr
        exact_mod_cast b.fit.trans (Nat.mul_le_mul_right _ b.offsets_le)
      _ = _ := by ring

/-! ### Encoding -/

def line : Fin b.a ↪ Fin b.offsets × Fin b.slopes :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using b.fit))

def slope (a : Fin b.a) := (b.line a).2

def point (t : f.Times) (a : Fin b.a) : Fin b.range :=
  ⟨(b.line a).1 + t.val * (b.slope a).val,
    Nat.add_lt_add_of_lt_of_le (b.line a).1.isLt
      (Nat.mul_le_mul (Nat.lt_succ_iff.mp t.isLt) (by have := (b.slope a).isLt; omega))⟩

lemma point_inj {a a' : Fin b.a} {t}
    (hs : b.slope a = b.slope a') (hp : b.point t a = b.point t a') : a = a' := by
  apply b.line.injective
  refine Prod.ext (Fin.ext ?_) hs
  simpa [point, hs] using congrArg Fin.val hp

lemma step (a : Fin b.a) (j : Fin f.n) :
    ((b.point j.succ a).val : ℤ) - (b.point j.castSucc a).val = (b.slope a).val := by
  simp [point]
  ring

def edge (j : Fin f.n) : Fin b.a ↪ Fin b.range × Fin b.range where
  toFun a := (b.point j.succ a, b.point j.castSucc a)
  inj' := by
    intro a a' h
    simp only [Prod.mk.injEq] at h
    refine b.point_inj (Fin.ext ?_) h.1
    have e := b.step a j
    rw [h.1,h.2,b.step] at e
    exact_mod_cast e.symm

def enc (t : f.Times) : b.State ↪ b.path.S where
  toFun x := ((b.slope x.1.1, x.1.2), (b.point t x.1.1, x.2))
  inj' := by
    rintro ⟨⟨a,i⟩,k⟩ ⟨⟨a',i'⟩,k'⟩ h
    change ((_,i),(_,k)) = ((_,i'),(_,k')) at h
    simp only [Prod.mk.injEq] at *
    exact ⟨⟨b.point_inj h.1.1 h.2.1, h.1.2⟩, h.2.2⟩

end Box

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
