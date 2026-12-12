module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineBook
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.LiftSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec

/-! # Building the lift for noisy transfer

Apply the midpoint relay independently to all stations. Each combined
branch picks just one sign for the whole computation: there is a
sign keeping total price under control. These choices are fixed once
and for all. Thus we get a single integral linear map on raw
coordinates with the required price properties.

And when both signs encode the same computation it recovers the
powered readout, with catalyst wires appended (and trimmed).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Real
open scoped Classical

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene

open Robust

variable (c : Scene)

abbrev Stripe := Fin c.p → Fin 2
abbrev Switch := Relay.Device c.U c.Stripe

theorem switch (h : Relay.Principle) : Nonempty c.Switch :=
  h c.U c.big _ (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl)

variable (M : c.Switch)

abbrev aux : Catalyst where
  C := M.C
  binary := M.binary

abbrev W := c.Cable (c.aux M)
abbrev F := c.Full (c.aux M)
abbrev Path := Fin c.k → M.Branch

/-- Station bits at their endpoints. -/
def stations (i : Fin c.p → c.In) : Fin c.p → c.Word :=
  fun l => (i l).2.2

/-- Pair the station bits with those received at the midpoint. -/
def flags (j : Fin c.k) (i : c.Hide) : c.Stripe × c.Stripe :=
  (fun l => (i.1 l).2.2 j, fun l => i.2 l j)

def kernel (r : c.Path M) (i : c.Hide) (w : c.W M) : ℤ :=
  ∏ j, M.T (r j) (c.flags j i, w j)

/-- Summing branches exactly forwards station bits. -/
lemma kernel_sum (i : c.Hide) (w : c.W M) :
    (∑ r, (c.kernel M r i w : ℂ)) =
      if c.stations i.1 = i.2 then c.idOn (c.aux M) w else 0 := by
  simp only [kernel, Int.cast_prod]
  rw [← Fintype.prod_sum (fun j r => (M.T r (c.flags j i, w j) : ℂ))]
  simp_rw [← Int.cast_sum, ← Finset.sum_apply, M.sum]
  simp only [tmul_apply, wire, flags, Int.cast_mul, apply_ite (Int.cast (R := ℂ)),
    Int.cast_one, Int.cast_zero, Finset.prod_mul_distrib]
  erw [@Finset.prod_boole]
  rw [ite_mul, one_mul, zero_mul]
  refine @if_congr _ _ _ ?_ ?_ _ _ _ _ ?_ rfl rfl
  simp only [Finset.mem_univ, forall_const, stations, funext_iff]
  exact forall_comm

lemma path_bits : bits (c.Path M) ≤ c.N ^ 3 := by
  rw [bits_fun, Nat.card_fin, pow_succ' _ 2]
  exact mul_le_mul c.k_le M.size (bits_nonneg _) c.pos.le

lemma kernel_energy (r : c.Path M) (i : c.Hide) :
    (∑ w, ‖(c.kernel M r i w : ℂ)‖ ^ 2) ≤
      (2 : ℝ) ^ (c.N ^ 101) * (Fintype.card M.C : ℝ)^c.k := by
  simp only [kernel, Int.cast_prod, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j w => ‖(M.T (r j) (c.flags j i, w) : ℂ)‖ ^ 2)]
  calc
    _ ≤ ∏ _ : Fin c.k, (2 : ℝ) ^ (c.N ^ 100) * (Fintype.card M.C : ℝ) := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro j _
      apply le_trans _ (M.energy (r j))
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.single_le_sum (f := fun x => ∑ y, ‖(M.T (r j) (x,y) : ℂ)‖ ^ 2)
        _ (Finset.mem_univ (c.flags j i))
      intros; positivity
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← rpow_mul_natCast (by norm_num)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact rpow_le_rpow_of_exponent_le (by norm_num)
        (by simpa [pow_succ] using
          mul_le_mul_of_nonneg_left c.k_le (pow_nonneg c.pos.le 100))

/-- Place the kernel on visible and hidden indices. -/
def gate (r : c.Path M) (x : c.F M × c.Hide) : ℂ :=
  c.kernel M r x.2 x.1.2

lemma switch_path (r : c.Path M) :
    ∃ s, TP ((c.full (c.aux M)).prod (c.hidden s)) (c.gate M r)
      (c.toll (c.aux M) + c.N ^ 3) := by
  choose w hw hp using (fun j => M.price (r j) (fun s => c.u s j) c.y
    (fun s => c.mid s j) (c.diam j))
  have avg : ((∑ j, w j false) + (∑ j, w j true))/2 ≤ c.toll (c.aux M) + c.N ^ 3 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply (Finset.sum_le_sum (fun j _ => hw j)).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, pow_succ' _ 2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right c.k_le (sq_nonneg _))
  obtain ⟨s,hs⟩ : ∃ s, ∑ j, w j s ≤ c.toll (c.aux M) + c.N ^ 3 := by
    by_contra! e
    linarith only [avg, e false, e true]
  refine ⟨s, TP.mono ?_ hs⟩
  unfold gate kernel
  simp only [Int.cast_prod]
  apply TP.prod (T := fun j (x : c.F M × c.Hide) => (M.T (r j) (c.flags j x.2, x.1.2 j) : ℂ))
  intro j _
  apply (hp j s).pull (f := fun x : c.F M × c.Hide => (c.flags j x.2, x.1.2 j))
  intro z x y e
  exact ⟨⟨fun h => funext (fun l => (e.2.1 l).2.2 j h),
    fun h => funext (fun l => congrFun (congrFun (e.2.2 h) l) j)⟩,
    e.1.2 j⟩

def sign (r : c.Path M) : Bool := (c.switch_path M r).choose

def output (z : c.Raw → ℂ) (x : c.F M) : ℂ :=
  ∑ r : c.Path M, ∑ i : c.Hide,
    z (c.sign M r, x.1, i) * (c.kernel M r i x.2 : ℂ)

lemma output_ref (A : c.In → ℂ) (X : c.Slot → ℂ) :
    c.output M (c.encode (fun i => A i.2) X) =
      tmul (tpow (c.observe A X) c.p) (c.idOn (c.aux M)) := by
  funext x
  let D := c.encode (fun i => A i.2) X
  rw [tmul_apply]
  change (∑ r : c.Path M, ∑ i : c.Hide, D (false, x.1, i) *
    (c.kernel M r i x.2 : ℂ)) = _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, c.kernel_sum]
  have rd : (∑ i, D (false, x.1, i, c.stations i)) = tpow (c.observe A X) c.p x.1 :=
    c.direct (fun i => A i.2) X false _
  rw [Fintype.sum_prod_type, ← rd, Finset.sum_mul]
  simp

lemma output_tp {z : c.Raw → ℂ} {w : ℝ} (h : c.Priced z w) :
    TP (c.full (c.aux M)) (c.output M z) (w + c.toll (c.aux M) + c.N ^ 4) := by
  have step (r : c.Path M) :
      TP (c.full (c.aux M)) (fun x => ∑ i : c.Hide,
        z (c.sign M r, x.1, i) * c.gate M r (x,i)) (w + (c.toll (c.aux M) + c.N ^ 3)) := by
    have loc : ((c.full (c.aux M)).prod (c.hidden (c.sign M r))).Local
        (c.strip (c.sign M r)) (fun x => (x.1.1, x.2)) :=
      fun _ _ _ e => ⟨e.1.1, e.2⟩
    exact (((h _).pull loc).mul (c.switch_path M r).choose_spec).contract
  exact (TP.sum (c.width_full _) step).mono (by
    linarith only [c.path_bits M, c.absorb (x := 101) (by norm_num)
      (show 3 < 4 by decide)])

def block (i : c.Raw) (r : c.Path M) (x : c.F M) : ℤ :=
  if i.1 = c.sign M r ∧ i.2.1 = x.1 then c.kernel M r i.2.2 x.2 else 0

abbrev volume := c.book (c.aux M)

def matrix (i : c.Raw) : (c.volume M).Index → ℤ :=
  c.trim (c.aux M) (fun x => ∑ r, c.block M i r x)

lemma matrix_act (z : c.Raw → ℂ) :
    Lift.act (c.matrix M) z = c.trim (c.aux M) (c.output M z) := by
  funext x
  rw [Lift.act_apply]
  by_cases h : c.valid _ x
  · simp only [matrix, trim, ite_eq_left h, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := c.Tape)]
    simp [block, ite_and, Finset.sum_ite_irrel]
  · simp [matrix, trim, h]

def cheap : ℝ := c.target - 1 / c.N ^ 11

lemma discounted_tp {z : c.Raw → ℂ} (h : c.Priced z (c.p * c.cheap)) :
    TP (c.volume M).layout (Lift.act (c.matrix M) z) ((c.volume M).cost - 10^5) := by
  rw [c.matrix_act]
  refine (c.trim_tp _ (c.output_tp M h)).mono ?_
  have scale : c.p * c.cheap = c.p * c.target - c.N ^ 19 := by
    rw [cheap, mul_sub, c.cast_p]
    have := c.pos
    field_simp
  rw [scale]
  linarith only [c.book_cost (c.aux M),
    c.absorb (x := 2) (by norm_num) (show 4 < 19 by decide),
    c.num_pow (x := 10^5 + 20) (i := 4) (by norm_num) (by decide)]

lemma column_tp (i : c.Raw) :
    TP (c.volume M).layout (fun x => (c.matrix M i x : ℂ))
      ((c.volume M).cost + c.B) := by
  let z : c.Raw → ℂ := fun j => if j = i then 1 else 0
  have eq : Lift.act (c.matrix M) z = fun x => (c.matrix M i x : ℂ) := by
    funext x
    rw [Lift.act_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro j _ h; simp [z,h]
    · simp
  rw [← eq, c.matrix_act]
  refine (c.trim_tp _ (c.output_tp M (c.priced_all z))).mono ?_
  have h : (0 : ℝ) ≤ c.p * c.target := mul_nonneg (Nat.cast_nonneg _) c.target_nonneg
  unfold B
  linarith only [h, c.book_cost (c.aux M),
    c.absorb (x := 3) (by norm_num) (show 33 < 1000 by decide),
    c.pmono (show 4 ≤ 33 by decide),
    c.num_pow (x := 20) (i := 33) (by norm_num) (by decide)]

lemma block_energy (i : c.Raw) (r : c.Path M) :
    energy (fun x => (c.block M i r x : ℂ)) ≤
      (2 : ℝ)^(c.N ^ 101) * energy (c.volume M).tensor := by
  rw [energy, Fintype.sum_prod_type, Finset.sum_eq_single i.2.1]
  · by_cases h : i.1 = c.sign M r
    · simp only [block, h, and_self, ↓reduceIte]
      exact (c.kernel_energy M r _).trans
        (mul_le_mul_of_nonneg_left (c.lower_book (c.aux M)) (by positivity))
    · simp only [block, h, false_and, ↓reduceIte, Int.cast_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact mul_nonneg (by positivity) (energy_nonneg _)
  · intro j _ hj
    simp [block, Ne.symm hj]
  · simp

theorem bounded : Lift.Bounded (c.volume M) (c.matrix M) c.B where
  large := c.large
  card := c.card_raw
  price := c.column_tp M
  size i := by
    have e : (fun x => (c.matrix M i x : ℂ)) =
        c.trim (c.aux M) (∑ r, fun x => (c.block M i r x : ℂ)) := by
      funext x; simp [matrix, trim, Finset.sum_apply]
    rw [e]
    refine (c.trim_sum_sq _ _).trans ((Lift.energy_sum_le_card_sq
      (c.block_energy M i)).trans ?_)
    rw [← mul_assoc, ← rpow_bits, ← rpow_mul_natCast (by norm_num),
      ← rpow_add (by norm_num)]
    refine mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (energy_nonneg _)
    push_cast
    unfold B
    linarith only [c.path_bits M, c.pmono (show 3 ≤ 101 by decide),
      c.absorb (x := 3) (by norm_num) (show 101 < 1000 by decide)]

theorem noisy (t : c.Pair) :
    ∃ X : c.Slot → ℂ,
      Noisy (c.volume M)
        (Lift.act (c.matrix M) (c.encode (fun i => (t.A i : ℂ)) X)) := by
  obtain ⟨X,hx,he⟩ := Pair.observe_exists c t
  refine ⟨X, c.binary_book _, c.width_book _, ?_⟩
  apply (c.bounded M).close (z₀ := c.encode (fun i => t.ref i.2) X)
  · rw [c.matrix_act, c.output_ref, energy, energy, ← fsq, ← fsq]
    have h := c.trim_target (c.aux M) he
    exact (pow_le_pow_left₀ (fpos _) h 2).trans (by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num))
  · intro i
    rw [norm_sub_rev]
    refine (c.encode_err t.one_L t.ref_budget (fun _ => t.size _) hx
      (by intro j; rw [norm_sub_rev]; exact t.center _ _) i).trans ?_
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    unfold B
    linarith only [t.ref_budget,
      le_mul_of_one_le_right (pow_nonneg c.pos.le 10000) t.one_L,
      c.absorb (x := 4) (by norm_num) (show 1000 < 10000 by decide)]

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene
