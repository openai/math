module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ExactIntervals

public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Register Filter
open scoped Alphabet Matrix

variable {ι α β : Type}

namespace ComplexDigits

lemma below_retain {t : β → ℕ} {a n : ℕ} (h : ∀ j, t j ≤ a) (x : ComplexDigits n β) :
    Below a (retain t x) := by
  intro j
  rw [Bits.Below, Bits.Below, retain_val_re, retain_val_im]
  constructor <;>
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (h j))

end ComplexDigits

open Growth.LimitState

variable {M : DigitScale ι} {n b : ι → ℕ}
variable [Finite α] [Finite β]
variable {s : α → ι → ℕ} {t : β → ι → ℕ}

lemma DigitScale.quasi_retain [DigitScale.Facts] (M : DigitScale ι) (n : ι → ℕ) (t : β → ι → ℕ) :
    M.QuasiAdditive (fun i (x : ComplexDigits (n i) β) => ComplexDigits.retain (fun j => t j i) x) :=
  .sub .id ((M.quasi_injectAt ..).comp (M.quasi_slice ..))

namespace Register

lemma map_retain [StateSpace.Facts] [DigitScale.Facts] {a : ι → ℕ}
    (ht : ∀ᶠ i in M.U, ∀ j, t j i ≤ a i)
    {y : Register M.toScaledFamily n β} (hy : anchor _ _ 0 ≤ y)
    (hy' : y ≤ step M.toScaledFamily n β a) :
    Map (fun i => ComplexDigits.retain (fun j => t j i)) y y := by
  refine Map.anti_right ?_ hy'
  rw [step_eq_back]
  refine (map_to_back (M.quasi_cut ..)).mpr
    ⟨map_of_bounds (M.quasi_retain ..) hy le_rfl, ?_⟩
  apply (map_thin .zero ..).congr_eventually
  exact ht.mono fun _ h _ => ((ComplexDigits.below_retain h _).cut_zero _).symm

variable {g : Matrix β α (UltraGerm M.U ℂ)} {m : Matrix β α (UltraGerm M.U ℤ)}

/-! ### Arrow descent

Use the exact identity: discarding the contribution from retained low
bits gives the downstairs label map. Since retaining low bits is a self-map
of the wire target, the discarded summand itself works on label maps; and
we can subtract.
-/

lemma slice_q_sub_retain
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k)) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice (fun j => s j i) (b i) (q n g i x) -
        ComplexDigits.slice (fun j => s j i) (b i) (q n g i (ComplexDigits.retain (fun j => t j i) x)) =
          q b (m.map (glow M.U)) i (ComplexDigits.slice (fun j => t j i) (b i) x) := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨m, rfl⟩ := matrixGerm_surjective M.U m
  let := Fintype.ofFinite β
  have he' : ∀ᶠ i in M.U, ∀ k j,
      2 ^ t j i * (g i)ᵀ k j = 2 ^ s k i * (m i)ᵀ k j := by
    simp only [eventually_all]
    intro k j
    apply Germ.coe_eq.mp
    exact he j k
  filter_upwards [hs, he', q_flicker M.U n g, q_glow M.U b m] with i hs he hg hm x
  rw [hg, hm, sub_eq_iff_eq_add']
  exact ComplexDigits.slice_round_int hs he x

/-- Descending an arrow through the strip. -/
lemma Arrow.slice [StateSpace.Facts] [DigitScale.Facts]
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    (h : Arrow g x y)
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    {a : ι → ℕ} (ht : ∀ᶠ i in M.U, ∀ j, t j i ≤ a i)
    (hy : anchor _ _ 0 ≤ y) (hy' : y ≤ step M.toScaledFamily n β a) :
    Arrow (m.map (glow M.U)) (strip s b x) (strip t b y) := by
  refine (map_from_forward (M.quasi_slice ..)).mpr
    ⟨?_, map_of_bounds (M.quasi_q ..) le_rfl (strip_upper ..)⟩
  have h₁ := (map_strip s b x).comp h.map
  exact (h₁.sub (h₁.comp (map_retain ht hy hy'))).congr_eventually (slice_q_sub_retain hs he)

/-! ### Commuting pulls

Now the integral matrix downstairs is small. We get the label square
commuting up to Near on **all** bits (not just the cold/hot wires).
First reduce to cuts at offset zero (using exact cut-of-floor);
then use approximate multiplicativity with the small integral
matrix factor at the output.
-/

lemma slice_zero_q_glow (hb : ∀ᶠ i in M.U, ∀ _ : α, 0 + b i ≤ n i) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice 0 (b i) (q n (m.map (glow M.U)) i x) =
        q b (m.map (glow M.U)) i (ComplexDigits.slice 0 (b i) x) := by
  let := Fintype.ofFinite β
  obtain ⟨m, rfl⟩ := matrixGerm_surjective M.U m
  filter_upwards [hb, q_flicker M.U n (fun i => (m i).map (Int.castRingHom ℂ)), q_glow M.U b m]
    with i hi hg hm x
  change q n ((matrixGerm M.U m).map (glow M.U)) i = _ at hg
  rw [hg, hm]
  have hr : ComplexDigits.retain 0 x = 0 := by
    have e := (ComplexDigits.below_retain (t := 0) (a := 0) (fun _ => le_rfl) x).cut_zero (n i)
    exact Eq.trans (funext fun _ => Prod.ext (Bits.cut_self _).symm (Bits.cut_self _).symm) e
  have hzero : ComplexDigits.slice (n := n i) (α := α) 0 (b i) 0 = 0 :=
    funext fun _ => Prod.ext (Bits.cut_zero ..) (Bits.cut_zero ..)
  rw [ComplexDigits.slice_round_int (s := 0) (t := 0) (m := (m i)ᵀ)
    (g := ((m i).map (Int.castRingHom ℂ))ᵀ) hi (fun _ _ => rfl),
    hr, ComplexDigits.round_zero, hzero, zero_add]

lemma slice_q_eq_slice_zero {h : Matrix β α (UltraGerm M.U ℂ)}
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (he : ∀ j k, g j k = M.dy (s k) * h j k) :
    ∀ᶠ i in M.U, ∀ x,
      ComplexDigits.slice (fun j => s j i) (b i) (q n g i x) =
        ComplexDigits.slice 0 (b i) (q n h i x) := by
  obtain ⟨g, rfl⟩ := matrixGerm_surjective M.U g
  obtain ⟨h, rfl⟩ := matrixGerm_surjective M.U h
  let := Fintype.ofFinite β
  have he' : ∀ᶠ i in M.U, ∀ k j, (g i)ᵀ k j = 2 ^ s k i * (h i)ᵀ k j := by
    simp only [eventually_all]
    intro k j
    apply Germ.coe_eq.mp
    exact he j k
  filter_upwards [hs, he', q_flicker M.U n g, q_flicker M.U n h] with i hs he hg hh x
  funext k
  rw [hg, hh, ComplexDigits.slice_round hs, ComplexDigits.slice_round (s := 0)
    (fun j => (Nat.add_le_add_right (Nat.zero_le _) _).trans (hs j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he, mul_assoc, mul_div_cancel_left₀ _ (show (2 : ℂ) ^ s k i ≠ 0 by simp),
    Pi.zero_apply, pow_zero, div_one]

/-- The label-map square for small integral matrices. -/
lemma slice_q_near [DigitScale.Facts]
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (ht : ∀ᶠ i in M.U, ∀ j, t j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    (hm : M.Small m) :
    M.Near (fun i x => ComplexDigits.slice (fun j => s j i) (b i) (q n g i x))
      (fun i x => q b (m.map (glow M.U)) i (ComplexDigits.slice (fun j => t j i) (b i) x)) := by
  classical
  let := Fintype.ofFinite β
  let d := Matrix.diagonal (fun j => (M.dy (t j))⁻¹)
  have hd : M.Small d := by
    intro j k
    dsimp only [d]
    by_cases h : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq]
      refine M.K.log.sub_of_bounded (x := fun i => ((2 : ℂ) ^ t j i)⁻¹) 1
        (.of_forall fun i => ?_)
      rw [norm_inv, norm_pow, Complex.norm_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · rw [Matrix.diagonal_apply_ne _ h]
      exact M.K.log.good_zero
  have hh (j k) : g j k = M.dy (s k) * (d * m.map (glow M.U)) j k := by
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    rw [mul_left_comm, ← he, inv_mul_cancel_left₀ (M.dy_ne_zero _)]
  have hd' (j k) : (1 : Matrix β β (UltraGerm M.U ℂ)) j k = M.dy (t k) * d j k := by
    by_cases h : j = k
    · subst k; simp [d]
    · simp [d, h]
  have hb : ∀ᶠ i in M.U, ∀ _ : α, 0 + b i ≤ n i :=
    hs.mono fun _ hi k => (Nat.add_le_add_right (Nat.zero_le _) _).trans (hi k)
  refine .trans (.of_eventually (slice_q_eq_slice_zero hs hh)) ?_
  refine ((M.quasi_slice n 0 b).map_near (M.q_mul n hd hm.glow)).trans (.of_eventually ?_)
  filter_upwards [slice_zero_q_glow (m := m) hb, slice_q_eq_slice_zero ht hd',
    q_one (α := β) M.U n] with i h₁ h₂ h₃ x
  refine (h₁ _).trans (congrArg _ ?_)
  rw [← h₂, h₃, id_eq]

variable [StateSpace.Facts] [DigitScale.Facts]

/-- Commuting pulls for small integral matrices. -/
lemma pull_slice
    (hs : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i)
    (ht : ∀ᶠ i in M.U, ∀ j, t j i + b i ≤ n i)
    (he : ∀ j k, M.dy (t j) * g j k = M.dy (s k) * glow M.U (m j k))
    (hm : M.Small m)
    (y : Register M.toScaledFamily n β) :
    pull (m.map (glow M.U)) (strip t b y) = strip s b (pull g y) := by
  rw [pull, strip, strip, pull, ← forward_comp (M.quasi_slice ..) (M.quasi_q ..),
    ← forward_comp (M.quasi_q ..) (M.quasi_slice ..)]
  exact (forward_near ((M.quasi_slice ..).comp (M.quasi_q ..)) (slice_q_near hs ht he hm) ..).symm

/-! ## A criterion for commuting pushes

Applicable whenever strips commute with pulls. In particular, for the
integral case above.
-/

private lemma rank_push (g : Matrix β α (UltraGerm M.U ℂ))
    {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
    (hx : x ≤ anchor _ _ 1) (hy : anchor _ _ 0 ≤ y) :
    D (push g x) y = D x (pull g y) :=
  (defect_via_back (M.quasi_q ..) hy _).symm.trans (defect_via_forward (M.quasi_q ..) _ hx)

variable {p : Matrix β α (UltraGerm M.U ℂ)} {x : Register M.toScaledFamily n α}

/-- Base-change inequality. -/
lemma push_strip_le
    (sq : ∀ y : Register M.toScaledFamily n β, pull p (strip t b y) = strip s b (pull g y))
    (hx : Band 0 1 x) :
    push p (strip s b x) ≤ strip t b (push g x) := by
  rw [push_le (band_strip _ _ (band_push _ hx)).lower, ← le_pull (strip_upper ..), sq]
  exact strip_mono _ _ ((arrow_push ..).le_pull hx.upper)

/-- Propagation of base-change equality for pushes.

Suppose we have commutation of strips with pulls. Then, on an interval on
which the source strip preserves length differences, if commutation with
pushes holds at the bottom endpoint, it holds throughout. -/
lemma push_strip_range
    (sq : ∀ y : Register M.toScaledFamily n β, pull p (strip t b y) = strip s b (pull g y))
    {a z : Register M.toScaledFamily n α} (ha : anchor _ _ 0 ≤ a) (hz : z ≤ anchor _ _ 1)
    (gap : (strip s b z).length - (strip s b a).length = z.length - a.length)
    (base : push p (strip s b a) = strip t b (push g a))
    (hx : x ∈ Set.Icc a z) :
    push p (strip s b x) = strip t b (push g x) := by
  have hx' : Band 0 1 x := ⟨zero_le_one, ha.trans hx.1, hx.2.trans hz⟩
  let y := push g a
  have h₁ : strip t b y ≤ push p (strip s b x) :=
    base.ge.trans (push_mono _ (strip_mono _ _ hx.1))
  have hy : anchor _ _ 0 ≤ strip t b y :=
    (push_lower _ _).trans_eq base
  have h₂ := push_strip_le sq hx'
  refine eq_of_length_le h₂ ?_
  rw [← sub_le_sub_iff_right (length (strip t b y)), ← D_of_le (h₁.trans h₂), ← D_of_le h₁]
  refine (D_strip _ _ _ _).trans (le_of_eq ?_)
  rw [rank_push g hx'.upper (show anchor _ _ 0 ≤ y from push_lower ..),
    rank_push p (strip_upper ..) hy, sq, D_via_inf, D_via_inf]
  have h₃ : a ≤ pull g y := (arrow_push ..).le_pull (hx.1.trans hx'.upper)
  have h₄ : strip s b (x ⊓ pull g y) = strip s b x ⊓ strip s b (pull g y) :=
    forward_inf (M.quasi_slice ..) 1 ..
  rw [← h₄]
  exact ((intervalContraction_forward (M.quasi_slice ..) 1).length_sub gap hx
    ⟨le_inf hx.1 h₃, inf_le_left.trans hx.2⟩).symm

end Register

end OAI.NumberTheory.Transcendence.Schanuel
