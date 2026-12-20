module

public import OAI.NumberTheory.RankCircuits.Torque.Game.Jitter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

variable (d : Recipe) (q : Strip) (j : ℕ)

/-- Nominal stripe phase, excluding color sign. -/
def beat : ℤ :=
  if j = 0 then (if d.rank then 0 else -3)
  else (if d.rank then j+2 else 0)

def σz (b : Bool) : ℤ := if eSig d q b = 1 then 1 else -1
def offset (b : Bool) : ℤ := d.integer.choose * beat d j * σz d q b
def stroke (n : ℕ) (B ε : ℝ) : ℤ := ⌊ε * B * d.η / (d.N*n)⌋

def kShift {n} (B ε : ℝ) (i : Fin n × Bool) : ℤ :=
  stroke d n B ε * (n * 2 * offset d q j i.2 + i.1.val * 2 + 1 - n)

@[internal] def marker (ε : ℝˢ) : lane ⟶ᵢ fixed ℤ :=
  ★[B := shearBase](kShift d q j B ε)

@[internal] def markMany (ε : ℝˢ) {S : Obj} (f : S ⟶ᵢ lane) : S ⟶ᵢ fixed ℤ :=
  icomp (marker d q j ε) f

theorem σz_cast (b) : (σz d q b : ℝ) = eSig d q b := by
  rcases eSig_sign d q b with h|h <;> norm_num [σz,h]

lemma offset_independent (h : 0 < j ∨ d.rank = true) (b b') (q' : Strip) :
    offset d q j b = offset d q' j b' := by
  cases hr : d.rank
  · have hj := h.resolve_right (by simp [hr])
    simp [offset,beat,hr,hj.ne']
  · simp [offset,σz,eSig,hr]

lemma marker_independent (h : 0 < j ∨ d.rank = true) (ε) (q' : Strip) (i i' : lane)
    (hi : ifst i = ifst i') : marker d q j ε i = marker d q' j ε i' := by
  standardize with hi
  rw [kShift, kShift, hi, offset_independent d q j h _ i'.2 q']

lemma beat_diff (hj : 0 < j) (hj' : j ≤ d.N) :
    beat d j - beat d 0 = j+2 := by
  cases hr : d.rank
  · have hj1 := d.test hr
    simp only [beat,hr]; split <;> simp <;> omega
  · simp [beat,hj.ne',hr]

lemma beat_main_bound (hj : 0 < j) : |(beat d j : ℝ)| ≤ j+2 := by
  cases hr : d.rank <;> simp [beat,hj.ne',hr] <;> cash

def micro {n} (i : Fin n × Bool) : ℝ :=
  (beat d j : ℝ) * eSig d q i.2 + d.η * ((i.1.val*2 + 1) / n - 1)

lemma micro_bound {n} (i : Fin n × Bool) :
    |micro d q j i| ≤ |(beat d j : ℝ)| + d.η := by
  have s : |eSig d q i.2| = 1 := abs_eq (by norm_num) |>.mpr (eSig_sign ..)
  have b : (i.1.val : ℝ)+1 ≤ n := by exact_mod_cast i.1.isLt
  have m : |((i.1.val:ℝ)*2+1) / n - 1| ≤ 1 := by cash [b]
  unfold micro
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,s,mul_one,abs_mul,abs_of_pos d.jitter]
  cash [d.jitter,m]

lemma kPhase {n} (B ε : ℝ) (i : Fin n × Bool) :
    (kShift d q j B ε i : ℝ) = stroke d n B ε * n / d.η * micro d q j i := by
  unfold kShift offset micro
  push_cast
  rw [σz_cast]
  have p : 0 < (n:ℝ) := by exact_mod_cast i.1.pos
  have g : (d.integer.choose : ℝ) = (1/2)/d.η := by
    apply (eq_div_iff d.jitter.ne').mpr
    have e : 2 * (d.integer.choose : ℝ) = d.η⁻¹ := by
      rw [← inv_inv (2*_ : ℝ), ← d.integer.choose_spec]
    linear_combination d.η/2 * e + (1/2:ℝ) * inv_mul_cancel₀ d.jitter.ne'
  rw [g]
  have := d.jitter
  field_simp
  ring

lemma stroke_err (n) (hn : 0 < n) (B ε) :
    0 ≤ ε*B/d.N - stroke d n B ε * n/d.η ∧
    ε*B/d.N - stroke d n B ε * n/d.η ≤ n/d.η := by
  have e := Int.floor_le (ε * B * d.η / (d.N*n))
  have f := Int.lt_floor_add_one (ε * B * d.η / (d.N*n))
  have := d.jitter
  have : 0 < (d.N:ℝ) := by cash [d.casts]
  rw [le_div_iff₀ (by positivity)] at e
  rw [div_lt_iff₀ (by positivity)] at f
  unfold stroke
  constructor <;> field_simp <;> linarith only [e,f]

lemma kBound {n} {B ε : ℝ} (h : 0 ≤ ε*B) (i : Fin n × Bool) :
    |(kShift d q j B ε i : ℝ)| ≤ (ε*B/d.N) * (|(beat d j : ℝ)| + d.η) := by
  have s : 0 ≤ (stroke d n B ε : ℝ) := by
    have : 0 ≤ ε*B*d.η := mul_nonneg h d.jitter.le
    unfold stroke; positivity
  have := d.jitter
  rw [kPhase, abs_mul, abs_of_nonneg (by positivity : 0 ≤ stroke d n B ε * n / d.η)]
  exact mul_le_mul (sub_nonneg.mp (stroke_err d n i.1.pos B ε).1) (micro_bound ..)
    (abs_nonneg _) (div_nonneg h (by positivity))

lemma marker_bound {ε} (h : 0 ≤ ε) (i : lane) :
    |(marker d q j ε i : ℝˢ)| ≤ (ε * shearBase / std (d.N : ℝ)) *
      std (|(beat d j : ℝ)| + d.η) := by
  have : 0 ≤ ε * shearBase := mul_nonneg h (by trop)
  standardize with this
  exact kBound _ _ _ this i

lemma micro_jitter {n r} (t : Teeth n r) (i : Fin n × Bool) :
    |micro d q j i - (beat d j * eSig d q i.2 + d.η * jitter r i.1)| ≤ 2 / r := by
  unfold micro jitter
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos d.jitter]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (by cash [d.small]))
  have a : 1/(n:ℝ) ≤ 1/r := one_div_le_one_div_of_le (by exact_mod_cast t.pos)
    (by exact_mod_cast Nat.le_of_dvd t.1 t.2)
  rw [add_div, mul_div_right_comm]
  have b := abs_le.mp (t.center_error i.1)
  cash [a,b]

@[internal] def tune : Paint lane :=
  ★[r := comb](fun i => (beat d j : ℝ)*eSig d q i.2 + d.η*jitter r i.1)

lemma tune_eq (i : lane) :
    tune d q j i = std (beat d j : ℝ)*color d q i + std d.η * jitterU i := by standardize; rfl

lemma marker_error (ε) (i : lane) :
    |(marker d q j ε i : ℝˢ) - ε*shearBase/std (d.N:ℝ) * tune d q j i| ≤
      (pencilWidthN : ℝˢ)/std d.η * std (|(beat d j : ℝ)| + d.η)
       + |ε*shearBase/std (d.N:ℝ)| * (std (2:ℝ) / comb) := by
  have h := teethP
  standardize with h
  rw [kPhase]
  suffices ∀ a b c d e f g : ℝ, 0 ≤ a-b ∧ a-b ≤ e → |c| ≤ f → |c-d| ≤ g →
      |b*c - a*d| ≤ e*f + |a| *g by
    exact this _ _ _ _ _ _ _ (stroke_err d _ h.1 ..) (micro_bound ..) (micro_jitter _ _ _ h _)
  intro a b c x e f g h hc hd
  rw [← sub_add_sub_cancel _ (a*c)]
  refine (abs_add_le ..).trans ?_
  rw [abs_sub_comm (b*c), ← sub_mul, ← mul_sub, abs_mul, abs_mul]
  cash [h,hc,hd]

lemma marker_phase {ε : ℝˢ} (he : ε ≼ 1) (i : lane) :
    ((marker d q j ε i : ℝˢ)/shearBase - ε/std (d.N:ℝ) * tune d q j i)
      ≺ₐ[Q 399999] 1 := by
  have hs : 0 < shearBase := by trop
  rw [div_sub' hs.ne', mul_comm shearBase]
  have e : ε/std (d.N:ℝ) * tune d q j i * shearBase =
      ε*shearBase/std (d.N:ℝ) * tune d q j i := by ring
  rw [e]
  trop [marker_error d q j ε i]

lemma markMany_loads {ε : ℝˢ} (he : 0 ≤ ε) (h : ε ≼ 1)
    {S : Obj.{0}} (f : S ⟶ᵢ lane) : LoadsRaw (markMany d q j ε f) := by
  intro i
  rw [markMany, icomp_apply]
  trop [marker_bound d q j he (f i)]

end OAI.NumberTheory.RankCircuits.Prism
