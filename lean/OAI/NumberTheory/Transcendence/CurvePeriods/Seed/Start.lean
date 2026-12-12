module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Block
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Interpolation
import Mathlib.NumberTheory.Bertrand

/-!
# Seed startup

Build good starting resources following §i9; we combine

* the tropical cutting criterion to pick up labels on every clock,
* interpolation on the scalar register so we can simulate enough
  operators for cutting at the desired resolution,
* quantitative estimates on bit yields.

The tightest loss comes from scalar cutting. The budget is 0.60R,
the catalyst fee roughly 0.555R. We have to minimize other losses;
even one bit per clock would be enormous. This is why we can afford
to pay one extra catalyst bit for a **joint** label, not separately
for each clock. And it's why we do the bit calculations for cutting
very closely: per-clock trimming losses will be O(1/m²).

We can analyze slow clocks more generously. Still, there are
exponentially many samples, so we respect all combinatorics here
too (simplex vs. box).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Filter Topology Pace Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_pi bits_fun bits_prod)

/-! ## Bits -/

theorem bits_on_fun (X Y : Type) [Fintype X] :
    bits (X → Y) = Fintype.card X * bits Y := by
  rw [bits_fun, Nat.card_eq_fintype_card]

theorem bits_compare {X Y : Type} [Fintype X] [Fintype Y] {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : (Fintype.card X : ℝ) ≤ Fintype.card Y * (1 + δ)) :
    bits X ≤ bits Y + 2 * δ := by
  rcases isEmpty_or_nonempty X with _|_
  · rw [Tensor.bits_subsingleton]
    exact add_nonneg (Tensor.bits_nonneg _) (by positivity)
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hy := pos_of_mul_pos_left (hx.trans_le h) (by positivity)
  rw [bits_eq, bits_eq]
  apply le_trans (Real.logb_le_logb_of_le (by norm_num) hx h)
  rw [Real.logb_mul hy.ne' (by positivity)]
  gcongr
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0:ℝ) < 2)) hδ]

theorem bits_compare_nat {X Y : Type} [Fintype X] [Fintype Y]
    (h : Fintype.card X ≤ Fintype.card Y) : bits X ≤ bits Y := by
  simpa using bits_compare (X := X) (Y := Y) (le_refl 0) (by simpa)

theorem bits_pow2 (a : ℕ) :
    bits (Fin (2^a)) = (a : ℝ) := by
  rw [bits_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  norm_num

theorem bits_compare_fin {a b : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (a : ℝ) ≤ b * (1 + δ)) : bits (Fin a) ≤ bits (Fin b) + 2*δ :=
  bits_compare hδ (by simpa)

theorem bits_block {s : ℕ} (hs : 0 < s) (t : ℕ) :
    bits (Fin ((s + 2)*t)) ≤ bits (Fin (s*t)) + 4 / s := by
  rw [show (4 : ℝ) / s = 2 * (2 / s) by ring]
  apply bits_compare_fin (by positivity)
  push_cast
  apply le_of_eq
  field_simp

theorem bits_simplex (d : Type) [Fintype d] (n : ℕ) :
    bits (Simplex d n) ≤ Fintype.card d * bits (Fin (n+1)) := by
  classical
  rw [← bits_on_fun]
  let enc (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact bits_compare_nat (Fintype.card_le_of_injective enc
    (fun _ _ h => Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))))

/-- Splitting simplex coordinates into high part (simplex) and
low part (box): exact bit upper bound. -/
theorem bits_simplex_split (d : Type) [Fintype d] {n k q : ℕ} (hq : 0 < q) (hn : n ≤ k * q) :
    bits (Simplex d n) ≤ bits (Simplex d k) + Fintype.card d * bits (Fin q) := by
  classical
  have := Fin.pos_iff_nonempty.mp hq
  let enc (x : Simplex d n) : Simplex d k × (d → Fin q) :=
    (⟨fun j => x.val j / q, Nat.le_of_mul_le_mul_right (by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans (x.bound.trans hn)) hq⟩,
     fun j => ⟨_, Nat.mod_lt (x.val j) hq⟩)
  rw [← bits_on_fun, ← bits_prod]
  apply bits_compare_nat
  refine Fintype.card_le_of_injective enc fun x y h => Simplex.ext (funext fun j => ?_)
  simpa [enc, Nat.mod_add_div] using congrArg
    (fun z : Simplex d k × (d → Fin q) => (z.2 j).val + q * z.1.val j) h

variable {L : ℕ}

/-! ## Slow-clock cuts -/

namespace SlowCuts

def s (L : ℕ) := (2 ^ (L^2))^6
def k (L : ℕ) := s L ^ 2

theorem s_pos (L : ℕ) : 0 < s L := by unfold s; positivity
theorem k_pos (L : ℕ) : 0 < k L := pow_pos (s_pos _) _

variable (d : Type) [Fintype d]

abbrev Blocks (L : ℕ) := Samples L → Simplex d (k L)
abbrev Inner (t : Samples L → ℕ) := (i : Samples L) → d → Fin (s L * t i)

def cuts (t : Samples L → ℕ) : Cuts (Samples L × d) (Blocks d L) (Inner d t) where
  s := s L
  t a := t a.1
  name b a := (b a.1).val a.2
  inner j a := (j a.1 a.2).val
  name_inj _ _ h := funext fun i => Simplex.ext (funext fun z => congrFun h (i,z))
  inner_inj _ _ h := funext fun i => funext fun z => Fin.ext (congrFun h (i,z))
  inner_lt j a := (j a.1 a.2).isLt

def index (p : Pace L) (a : SlowMono p d) (u : Samples L × d) : ℕ :=
  (a u.1).val u.2

structure FitsLen (p : Pace L) (t : Samples L → ℕ) : Prop where
  len (i) : slowLen p i = (k L + 2*Fintype.card d) * ((s L + 1) * t i)
  big : 1 + 20 * Fintype.card d ≤ 2 ^ (L^2)

variable {d} {p : Pace L} {t : Samples L → ℕ}

namespace FitsLen

variable (f : FitsLen d p t)
include f

theorem pos (i) : 0 < t i :=
  Nat.pos_of_ne_zero fun he =>
    (slowLen_pos p i).ne' (by rw [f.len, he, mul_zero, mul_zero])

theorem input_le (x : Blocks d L × Inner d t) (i) :
    ∑ z, (cuts d t).input x (i,z) ≤ slowLen p i := by
  rw [f.len]
  calc
    _ ≤ ∑ z : d, ((x.1 i).val z + 2) * ((s L + 1) * t i) :=
      Finset.sum_le_sum fun z _ => (Cut.input_lt (x.2 i z).isLt).le
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2]
      gcongr
      exact (x.1 i).bound

theorem output_le (x : Blocks d L × Inner d t) (i) :
    ∑ z, (cuts d t).output x (i,z) ≤ slowLen p i :=
  le_trans (Finset.sum_le_sum fun z _ => (Cut.preceding (x.2 i z).isLt).le) (f.input_le x i)

private theorem margin (i) :
    (1 + 20 * Fintype.card d) * k L * t i ≤ slowGrowth p i := by
  rw [slowGrowth, f.len, Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ ≤ 2 ^ (L^2) * k L * t i * (2 ^ (L^2))^5 := by gcongr; exact f.big
    _ = k L * (s L * t i) := by rw [s]; ring
    _ ≤ _ := by gcongr <;> omega

omit [Fintype d] f in
private theorem bound (L : ℕ) :
    2 * (s L + 1) + 4 * (s L + 1)^2 ≤ 20 * k L := by
  rw [k]
  nlinarith [s_pos L]

theorem order (b : Blocks d L) (j l : Inner d t) (e : (cuts d t).Choices) (i) :
    ∑ z, ((cuts d t).offset b j l (i,z) + (e (i,z)).val) ≤ slowGrowth p i := by
  refine le_trans ?_ (f.margin i)
  calc
    _ ≤ ∑ z, ((b i).val z + 20 * k L) * t i := Finset.sum_le_sum fun z _ => by
      apply le_trans (Nat.add_le_add ((cuts d t).offset_le ..) (Nat.lt_succ_iff.mp (e (i,z)).isLt))
      rw [Cut.budget, ← add_mul, ← add_mul, add_assoc]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (bound L) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (b i).bound _))
      exact le_of_eq (by ring)

theorem simulate (b : Blocks d L) (j l : Inner d t) (e : (cuts d t).Choices) :
    ∃ w : (slowShape p d).B → ℂ, ∀ a c,
      ∑ o, w o * slowTensor p d ((), a, o, c) =
        ∏ u, op 0 ((cuts d t).offset b j l u + e u) (e u) (index d p c u) (index d p a u) := by
  classical
  let b' : (slowShape p d).B := fun i =>
    (⟨_, f.order b j l e i⟩, ⟨fun z => (e (i,z)).val,
      le_trans (Finset.sum_le_sum fun _ _ => Nat.le_add_left ..) (f.order b j l e i)⟩)
  refine ⟨fun o => if o = b' then 1 else 0, fun a c => ?_⟩
  rw [Fintype.prod_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem len_le (i) :
    slowLen p i ≤ k L * ((s L + 2)*t i) := by
  have hd : 4 * Fintype.card d ≤ s L :=
    le_trans (by have := f.big; omega) (Nat.le_self_pow (by decide : 6 ≠ 0) (2 ^ (L^2)))
  rw [f.len, ← mul_assoc, ← mul_assoc _ (s L + 2)]
  apply Nat.mul_le_mul_right
  rw [k]
  nlinarith [s_pos L]

theorem nonempty_part (i) : Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))

theorem bit_loss :
    bits (SlowMono p d) ≤ bits (Blocks d L × Inner d t) + 4 * Fintype.card d := by
  have := f.nonempty_part
  have sm : m L ≤ s L := by
    rw [s, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  rw [bits_prod, SlowMono, Blocks, Inner, bits_pi, bits_pi, bits_pi]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    bits_simplex_split d (mul_pos (by omega) (f.pos i)) (f.len_le i)) ?_
  rw [Finset.sum_add_distrib, add_assoc]
  gcongr
  simp only [bits_on_fun]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (bits_block (s_pos L) (t i)) (Nat.cast_nonneg _)) ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Samples,
    Fintype.card_fin, nsmul_eq_mul]
  gcongr 1
  have := s_pos L
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) (by positivity))
  exact le_of_eq (by ring)

theorem starts
    (hs : (2 * (Fintype.card (SlowMono p d) : ℝ))^4 ≤ Real.exp (p.light / 2 / 2))
    (hl : catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L : ℝ)^10) :
    Starts L (slowTensor p d) (p.light / 2) ((L : ℝ)^10) := by
  classical
  have := f.nonempty_part
  refine (cuts d t).starts L () (index d p) (index d p) ?_ ?_ f.simulate hs ?_
  · exact fun x => ⟨fun i => ⟨_, f.input_le x i⟩, rfl⟩
  · exact fun x => ⟨fun i => ⟨_, f.output_le x i⟩, rfl⟩
  · rw [gather, slowShape]
    dsimp only
    rw [Tensor.bits_subsingleton]
    linarith only [f.bit_loss, hl]

end FitsLen

variable (d)

theorem block_bits (L : ℕ) :
    bits (Blocks d L) ≤ m L * (Fintype.card d * (12 * (L : ℝ)^2 + 1)) := by
  rw [Blocks, bits_on_fun, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ((bits_simplex d _).trans ?_) (by positivity)
  gcongr
  have h := bits_pow2 (12*L^2+1)
  push_cast at h
  rw [← h]
  refine bits_compare_nat ?_
  rw [Fintype.card_fin, Fintype.card_fin, pow_succ,
    show 12*L^2 = L^2*6*2 by ring, pow_mul, pow_mul 2]
  exact (Nat.add_le_add_left (k_pos L) _).trans_eq (mul_two (k L)).symm

theorem eventually_fee :
    ∀ᶠ L : ℕ in atTop,
      catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L : ℝ)^10 := by
  filter_upwards [(bend_small 2).eventually (ge_mem_nhds zero_lt_one),
    (bend_small 0).eventually (ge_mem_nhds zero_lt_one),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one),
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).eventually_ge_atTop (21+92*Fintype.card d)]
    with L h2 h0 hb hl
  have hL : 21 + 92 * Fintype.card d ≤ (L : ℝ)^10 := by exact_mod_cast hl
  unfold catalystFee
  have hd := Nat.cast_nonneg (α := ℝ) (Fintype.card d)
  linarith only [mul_le_mul_of_nonneg_left (block_bits d L) (bend_nonneg L),
    mul_le_mul_of_nonneg_right h2 hd, mul_le_mul_of_nonneg_right h0 hd, hd, hb, hL]

theorem eventually_starts :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      Starts L (slowTensor p d) (p.light / 2) ((L : ℝ)^10) := by
  filter_upwards [eventually_fee d, tendsto_m.eventually_ge_atTop (1+20*Fintype.card d)] with L hl hb
  have := k_pos L
  filter_upwards [eventually_dvd L (d := (k L + 2*Fintype.card d) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (slowMono_sublight d L)).pow 4).bound
      (by norm_num : (0:ℝ) < 1/4)] with p hd hs
  choose t ht using fun i => show _ ∣ slowLen p i from dvd_mul_of_dvd_right (hd i) _
  have f : FitsLen d p t :=
    ⟨fun i => (ht i).trans (mul_assoc ..), hb.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _))⟩
  exact f.starts (hs.trans_eq (congrArg Real.exp (by ring))) hl

end SlowCuts

/-! ## Bundle results -/

theorem bundle_starts (d : Type) [Fintype d] :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      Starts L (b.tensor p d) p.light ((L : ℝ)^10) := by
  filter_upwards [SlowCuts.eventually_starts d] with L h
  filter_upwards [h] with p hp b hb
  exact b.starts p d hb hp

theorem bundle_passive (d : Type) [Fintype d] (L : ℕ) :
    ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      Passive L (b.tensor p d) p.light (b.shape p d).gather := by
  filter_upwards [eventually_bundle_card d L, (slowHeight_sublight d L).bound_one] with p hc hh b hb
  exact {
    card := (hc b hb).trans (Real.exp_le_exp.mpr (by linarith [p.light_pos]))
    norm z := (norm_bundle p d b z).trans hh
    integer z := Subring.mem_bot.mpr ⟨_, b.map_tensorOver p d (Int.castRingHom ℂ) z⟩
    price := price_gather L _
  }

/-! ## Reading the scalar clocks

To obtain startup operators, we use a large family of actual
shifts for diagonal interpolation. Our choice of variables
will realize every desired point on the diagonal, by radix
digits as lane-offsets.
-/

theorem radix {b n t : ℕ} (h : t < b^n) :
    ∃ z : Fin n → Fin b, (t : ℂ) = ∑ i, ((z i).val : ℂ) * (b : ℂ) ^ i.val := by
  obtain ⟨z,hz⟩ := finFunctionFinEquiv.surjective (⟨t,h⟩ : Fin (b^n))
  have he := (finFunctionFinEquiv_apply z)
  rw [hz] at he
  exact ⟨z, by exact_mod_cast he⟩

theorem eventually_tail (L : ℕ) :
    ∀ᶠ p in fast L, ∀ i, 4 * (∑ j, if i < j then p.D j else 0) ≤ extra p i := by
  filter_upwards [D_tail_le L (↑((2:ℕ) ^ (L^2) * 4) : ℝ)] with p hp i
  have h : 2 ^ (L^2) * 4 * ∑ j ∈ Finset.Ioi i, p.D j ≤ p.D i := by exact_mod_cast hp i
  rw [← Finset.sum_filter, show Finset.univ.filter (i < ·) = Finset.Ioi i by ext; simp,
    extra, Nat.le_div_iff_mul_le (by positivity), mul_comm, ← mul_assoc]
  exact h

def Readable (p : Pace L) (x : Vars L → ℂ) : Prop :=
  Reads p.D (extra p) (step (s := 0) x)

theorem eventually_readable (hL : 0 < L) :
    ∀ᶠ p in fast L, ∃ x, Readable p x := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ (L^2)) (by positivity)
  filter_upwards [eventually_tail L, eventually_dvd L hq.pos] with p ht hd
  let x : Vars L → ℂ := fun v => (K L 0 : ℂ) ^ v.1.val
  refine ⟨x, Diagonal.interpolate hq ?_ _ ?_⟩
  · intro i
    refine ⟨p.D i / q, (Nat.mul_div_cancel' (hd i)).ge, ?_⟩
    have h : 2 * (p.D i / q) ≤ extra p i := by
      rw [extra, Nat.le_div_iff_mul_le (by positivity), mul_right_comm]
      exact le_trans (Nat.mul_le_mul_right _ hlo.le) (Nat.mul_div_cancel' (hd i)).le
    have aux {a b c d : ℕ} : 2*a ≤ c → 4*b ≤ c → c ≤ d → a + 2*b ≤ min c d := by omega
    exact aux h (ht i) (extra_le p i)
  · intro t ht
    have hq' : q ≤ 2 ^ (3 * L^2) := by
      apply le_trans hhi
      rw [← pow_succ', ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by have := pow_pos hL 2; omega)
    have h : t < K L 0 ^ r L := lt_of_lt_of_le ht (le_trans (Nat.pow_le_pow_left hq' _) (by
      rw [← pow_mul, mul_right_comm]; exact K_lower hL 0))
    obtain ⟨z,hz⟩ := radix h
    exact ⟨fun i => ⟨(z i).val, by constructor <;> omega⟩, funext fun _ => by simp [step, x, hz]⟩

theorem push_weights {A B : Type} [Fintype A] [Fintype B] (f : A → B) (w : A → ℂ) :
    ∃ v : B → ℂ, ∀ t : B → ℂ, ∑ b, v b * t b = ∑ a, w a * t (f a) := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then w a else 0, fun t => ?_⟩
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem Readable.simulate {p : Pace L} {x : Vars L → ℂ}
    (h : Readable p x) (a e : Cells L → Samples L → ℕ)
    (he : ∀ c i, e c i ≤ extra p i) :
    ∃ w : (scalarShape p 0).B → ℂ, ∀ u v,
      ∑ b, w b * scalarAt p 0 x ((), u, b, v) =
        ∏ c, ∏ i, op 0 (a c i) (e c i) (v c i).val (u c i).val := by
  choose g hg using fun c => Reads.expand_op h (fun _ => 0) (a c)
  let f (j : Cells L → Offset L 0 × Monos (extra p)) : (scalarShape p 0).B :=
    fun c => ((j c).1, fun i =>
      ⟨((j c).2 i).val, e c i,
        ((j c).2 i).isLt.le.trans (extra_le_growth ..),
        (he c i).trans (Nat.le_add_left ..)⟩)
  obtain ⟨w,hw⟩ := push_weights f (fun j => ∏ c, g c (j c))
  refine ⟨w, fun u v => ?_⟩
  rw [hw]
  rw [Finset.prod_congr rfl (fun c _ => hg c (e c) (fun i => (v c i).val) (u c)), Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  rfl

/-! ## Scalar cutting -/

namespace ScalarCuts

def s (L : ℕ) := m L ^ 2

def k (L : ℕ) := 8 * s L * 2 ^ (L^2)

theorem s_pos (L : ℕ) : 0 < s L := pow_pos (m_pos _) _

theorem k_pos (L : ℕ) : 0 < k L := by have := s_pos L; unfold k; positivity

abbrev Blocks (L : ℕ) := Cells L → Samples L → Fin (k L)
abbrev Inner (t : Samples L → ℕ) := Cells L → (i : Samples L) → Fin (s L * t i)

def cuts (t : Samples L → ℕ) : Cuts (Cells L × Samples L) (Blocks L) (Inner t) where
  s := s L
  t a := t a.2
  name b u := (b u.1 u.2).val
  inner j u := (j u.1 u.2).val
  name_inj _ _ h := funext fun c => funext fun i => Fin.ext (congrFun h (c,i))
  inner_inj _ _ h := funext fun c => funext fun i => Fin.ext (congrFun h (c,i))
  inner_lt j u := (j u.1 u.2).isLt

structure FitsLen (p : Pace L) (t : Samples L → ℕ) : Prop where
  len (i) : p.D i = (k L + 1) * ((s L + 1) * t i)

variable {p : Pace L} {t : Samples L → ℕ}

namespace FitsLen

variable (f : FitsLen p t)
include f

theorem pos (i) : 0 < t i :=
  Nat.pos_of_ne_zero fun he => (p.D_pos i).ne' (by rw [f.len, he, mul_zero, mul_zero])

theorem nonempty_part (i) : Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))

theorem input_lt (x : Blocks L × Inner t) (c : Cells L) (i : Samples L) :
    (cuts t).input x (c,i) < p.D i := by
  rw [f.len]
  exact (Cut.input_lt (x.2 c i).isLt).trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (x.1 c i).isLt))

theorem output_lt (x : Blocks L × Inner t) (c : Cells L) (i : Samples L) :
    (cuts t).output x (c,i) < Dplus p i :=
  (Cut.preceding (x.2 c i).isLt).trans ((f.input_lt x c i).trans_le (D_le_Dplus ..))

theorem budget (i) : Cut.budget (s L) (t i) ≤ extra p i := by
  rw [extra, f.len, Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ = 4 * (s L + 1) * 2 ^ (L^2) * ((s L + 1) * t i) := by rw [Cut.budget]; ring
    _ ≤ k L * ((s L + 1) * t i) := by
      rw [k]
      gcongr 2
      have := s_pos L; omega
    _ ≤ _ := by gcongr; omega

theorem coord_bit (i) :
    bits (Fin (p.D i)) ≤ bits (Fin (k L)) + (bits (Fin (s L*t i)) + 4 / (s L)) := by
  have h : s L + 1 ≤ k L :=
    le_trans (by have := s_pos L; omega) (Nat.le_mul_of_pos_right (8 * s L) (by positivity))
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  have := Fin.pos_iff_nonempty.mp (mul_pos (by omega : 0 < s L + 2) (f.pos i))
  refine le_trans ?_ (add_le_add le_rfl (bits_block (s_pos L) (t i)))
  rw [← bits_prod]
  refine bits_compare_nat ?_
  simp only [Fintype.card_fin, Fintype.card_prod, f.len, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by linarith only [h])

theorem input_bits :
    bits (scalarShape p 0).A ≤ bits (Blocks L × Inner t) + 4 := by
  have := f.nonempty_part
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  rw [bits_prod]
  simp only [Blocks, Inner, bits_pi]
  apply le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => f.coord_bit i)
  rw [add_assoc]
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Cells, Samples, Fintype.card_fin, nsmul_eq_mul]
  rw [s, Nat.cast_pow]
  apply le_of_eq
  have := m_pos L
  field_simp

end FitsLen

theorem output_bits (hr : Rounded p) (hl : lam L * (m L : ℝ)^2 ≤ 1) :
    bits (scalarShape p 0).C ≤ bits (scalarShape p 0).A + 2 := by
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have := fun i => Fin.pos_iff_nonempty.mp (Dplus_pos p i)
  simp only [bits_pi]
  have h (i) := bits_compare_fin (a := Dplus p i) (b := p.D i) (lam_pos L).le
    (by rw [hr.Dplus_eq, mul_comm])
  apply le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => h i)
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Cells, Samples, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hl]

theorem block_bits (L : ℕ) :
    bits (Blocks L) = (m L : ℝ)^2 * (3 + 2 * L + (L : ℝ)^2) := by
  have hk : k L = 2 ^ (3 + L*2 + L^2) := by rw [pow_add, pow_add, pow_mul]; rfl
  rw [Blocks, bits_on_fun, bits_on_fun, hk, bits_pow2]
  simp only [Cells, Samples, Fintype.card_fin]
  push_cast
  ring

theorem eventually_fee :
    ∀ᶠ L in atTop, catalystFee L (Blocks L) + 124 ≤ 0.60 * R L := by
  filter_upwards [eventually_ge_atTop 100, tendsto_R.eventually_ge_atTop 10000,
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one)] with L hL hR hb
  have h : 3 + 2 * L + (L : ℝ)^2 ≤ 1.03 * (L : ℝ)^2 := by
    have : (100:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have h' : bits (Blocks L) ≤ 1.03 * H L := by
    rw [block_bits, H]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    push_cast
    exact le_of_eq (by ring)
  have hr : (10000 : ℝ) ≤ R L := by exact_mod_cast hR
  unfold catalystFee
  linarith only [mul_le_mul_of_nonneg_left h' (bend_nonneg L), bend_mul_H L, hb, hr]

theorem FitsLen.starts (f : FitsLen p t)
    {x : Vars L → ℂ} (hx : Readable p x) (hr : Rounded p)
    (hs : (2 * (Fintype.card (scalarShape p 0).A : ℝ))^4 ≤ Real.exp (p.light / 2))
    (hl : lam L * (m L : ℝ)^2 ≤ 1)
    (hf : catalystFee L (Blocks L) + 124 ≤ 0.60 * R L) :
    Starts L (scalarAt p 0 x) p.light (0.60 * R L) := by
  have := f.nonempty_part
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  refine (cuts t).starts L () (fun a u => (a u.1 u.2).val) (fun c u => (c u.1 u.2).val)
    (fun x => ⟨fun c i => ⟨_, f.input_lt x c i⟩, rfl⟩)
    (fun x => ⟨fun c i => ⟨_, f.output_lt x c i⟩, rfl⟩)
    ?_ hs ?_
  · intro b j l e
    simp only [Fintype.prod_prod_type]
    exact hx.simulate _ _ fun c i =>
      (Nat.lt_succ_iff.mp (e (c,i)).isLt).trans (f.budget i)
  · have hw : bits (scalarShape p 0).W = 0 := Tensor.bits_subsingleton Unit
    rw [gather, hw]
    linarith only [f.input_bits, output_bits hr hl, hf]

end ScalarCuts

open ScalarCuts in
/-- The scalar register at stage zero admits strong startup:
its value together with a catalyst can degenerate to an
equality-label target at near full price. -/
theorem scalar_starts :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      ∃ x, Starts L (scalarAt p 0 x) p.light (0.60 * R L) := by
  filter_upwards [eventually_gt_atTop 0, (lam_small 2).eventually (ge_mem_nhds zero_lt_one),
    eventually_fee] with L hL hl hf
  filter_upwards [eventually_readable hL, rounded L,
    eventually_dvd L (d := (k L + 1) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (scalar_A_sublight L 0)).pow 4).bound
      (by norm_num : (0:ℝ) < 1/2)] with p hx hr hd hs
  obtain ⟨x,hx⟩ := hx
  choose t ht using hd
  have f : FitsLen p t := ⟨fun i => (ht i).trans (mul_assoc ..)⟩
  exact ⟨x, f.starts hx hr (hs.trans_eq (congrArg Real.exp (by ring))) hl hf⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
