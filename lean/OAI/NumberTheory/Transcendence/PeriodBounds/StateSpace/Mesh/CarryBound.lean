module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ThermalShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.PoolClaims
import OAI.NumberTheory.Transcendence.Residue.Translation

/-!
# Digit arithmetic: spill out of a block

Basic borrow prediction and edge-crossing bounds. See also Schanuel.Register.CarryEntropy
(binary chart addition) and Word's addition formulas, Gear.Edge
(exact edge crossing probability via telescoping; used here).

Then: entropy cost of the high part of a change, given a bound on the
change in physical coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

namespace DigitRing

variable [Digit] {n a b : ℕ}
local notation "q" => Digit.val

/-- CarryBound from adding z on a. -/
def spill (x : DigitRing a) (z : ℤ) : ℤ := ((x.val : ℤ) + z) / (q:ℤ)^a

theorem spill_identity (x : DigitRing a) (z : ℤ) :
    ((x + ↑z).val : ℤ) + (q:ℤ)^a * spill x z = (x.val : ℤ) + z := by
  have e : x + ↑z = ((↑x.val + z : ℤ) : DigitRing a) := by simp
  rw [e, ZMod.val_intCast, Nat.cast_pow]
  exact Int.emod_add_mul_ediv ..

theorem cut_spill (h : n = a+b) (x : DigitRing n) (z : ℤ) :
    cut a b (x + (z : DigitRing n)) = cut a b x + spill (low (show a ≤ n by omega) x) z := by
  rw [← Equiv.symm_apply_apply (chart a b h) x]
  generalize chart a b h x = p
  obtain ⟨l, u⟩ := p
  let f := chart a b h
  have H : f.symm (l,u) + z = f.symm (l + z, u + spill l z) := by
    simp only [f, chart_symm_apply, place, pow_zero, one_mul, map_add, high_intCast]
    rw [show n-b = a by omega]
    have g := congrArg (Int.cast (R := DigitRing n)) (spill_identity l z)
    push_cast at g
    linear_combination -g
  change (f (f.symm (l,u) + z)).2 =
    (f (f.symm (l,u))).2 + spill (f (f.symm (l,u))).1 z
  rw [H, f.apply_symm_apply, f.apply_symm_apply]

theorem spill_small (x : DigitRing a) {z : ℤ} (h : |z| ≤ (q:ℤ)^a) :
    |spill x z| ≤ 1 := by
  have hx : (x.val : ℤ) < (q:ℤ)^a := by exact_mod_cast ZMod.val_lt x
  simp only [spill, abs_le] at *
  constructor
  · rw [Int.le_ediv_iff_mul_le (by omega)]
    omega
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by omega)]
    omega

theorem borrowed (x y : DigitRing a) :
    (borrows x y ∧ (x-y).val + y.val = x.val + q ^ a) ∨
      (¬ borrows x y ∧ (x-y).val + y.val = x.val) := by
  have := val_carry (x-y) y
  rw [sub_add_cancel] at this
  unfold borrows
  have := ZMod.val_lt (x-y)
  omega

theorem predict_borrow {h : ℕ} (hh : h ≤ n) (x y : DigitRing n)
    (hne : cut (n-h) h x ≠ cut (n-h) h y) :
    borrows x y ↔ borrows (cut (n-h) h x) (cut (n-h) h y) := by
  replace hne := (ZMod.val_injective _).ne hne
  simp only [borrows, cut_top_val (by omega : n ≤ (n-h)+h)] at *
  constructor
  · exact fun h => lt_of_le_of_ne (Nat.div_le_div_right h.le) hne
  · exact fun h => lt_of_not_ge fun hh => h.not_ge (Nat.div_le_div_right hh)

def debt (x y : DigitRing a) : ℤ := if x.val < y.val then 1 else 0

theorem cut_sub (h : n = a+b) (ha : a ≤ n) (x y : DigitRing n) :
    cut a b (x-y) = cut a b x - cut a b y - debt (low ha x) (low ha y) := by
  have eq1 (x : DigitRing a) (z : ℤ) (y : DigitRing a) (m : ℤ)
      (h : z = -(y.val : ℤ) - q^a * m) : spill x z = -debt x y - m := by
    rw [spill, h, ← add_sub_assoc, Int.sub_mul_ediv_left]
    · congr 1
      rw [← sub_eq_add_neg]
      unfold debt
      symm
      have g : (x.val : ℤ) < (q:ℤ)^a := by exact_mod_cast ZMod.val_lt x
      have g' : (y.val : ℤ) < (q:ℤ)^a := by exact_mod_cast ZMod.val_lt y
      apply le_antisymm
      · rw [Int.le_ediv_iff_mul_le (by omega)]
        split <;> omega
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by omega)]
        split <;> omega
    · have := Digit.prime.pos; positivity
  have hy : -(y.val : ℤ) = -((low ha y).val : ℤ) - q^a * (cut a b y).val := by
    rw [low_val, cut_top_val h.le, ← Nat.cast_pow]
    push_cast
    have := Int.emod_add_mul_ediv (y.val : ℤ) ((q:ℤ)^a)
    omega
  rw [show x-y = x + ((-(y.val : ℤ) : ℤ) : DigitRing n) by simp [sub_eq_add_neg],
    cut_spill h, eq1 _ _ _ _ hy, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  abel

theorem map_top (h : n = a+b) :
    (unif (DigitRing n)).map (cut a b) = unif _ := by
  refine ((unif _).map_map (chart a b h) Prod.snd).symm.trans ?_
  rw [map_unif,
    unif_prod, Law.map_snd_prod]

theorem map_low (h : a ≤ n) :
    (unif (DigitRing n)).map (low h) = unif _ := by
  refine ((unif _).map_map (chart a (n-a) (by omega : n = _)) Prod.fst).symm.trans ?_
  rw [map_unif,
    unif_prod, Law.map_fst_prod]

theorem near_spill (h : a ≤ n) {r : ℕ} {z : ℤ} (hz : |z| ≤ r) {x : DigitRing n}
    (hx : ¬ nearEdge a r x) :
    spill (low h x) z = 0 := by
  rw [abs_le] at hz
  unfold nearEdge at hx
  rw [spill, low_val, ← Nat.cast_pow]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Apply Gear's edge count to the low digit. -/
theorem spill_prob (h : a ≤ n) (z : ℤ) (hz : |z| < (q:ℤ)^a) :
    (unif (DigitRing n)).prob (fun x => spill (low h x) z ≠ 0) = |(z:ℝ)| / (q:ℝ)^a := by
  classical
  rw [prob_unif, div_eq_iff (by exact_mod_cast (Alphabet.card_pos (DigitRing n)).ne'),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Nat.cast_pow]
  refine OAI.NumberTheory.Transcendence.Residue.Translation.fraction (by rwa [Nat.cast_pow]) (low h)
    (Equiv.addRight z) (fun x => ?_) (fun x => ?_)
  · simp
  · simp only [Equiv.coe_addRight, map_add, map_intCast]
    rw [← spill_identity, Ne, Ne, eq_comm (a := (↑(ZMod.val _) : ℤ)), add_eq_left]
    rw [mul_eq_zero, or_iff_right (by have := Digit.prime.pos; positivity)]

theorem edge_prob (h : a ≤ n) (r : ℕ) :
    (unif (DigitRing n)).prob (nearEdge a r) ≤ 2 * r / (q:ℝ)^a := by
  have := Digit.prime.pos
  obtain hr | hr := lt_or_ge r (q^a)
  · let z (i : Bool) : ℤ := if i then r else -(r:ℤ)
    apply le_trans (Law.union_bound (unif (DigitRing n)) Finset.univ
      (fun i x => spill (low h x) (z i) ≠ 0) ?_)
    · simp_rw [fun i => spill_prob h (z i) (by unfold z; split <;> simp <;> exact_mod_cast hr)]
      simp [z]; ring_nf; exact le_rfl
    · intro x _ hx
      rcases hx with hx | hx
      · refine ⟨false, Finset.mem_univ _, ne_of_lt ?_⟩
        rw [spill, low_val, Int.ediv_lt_iff_lt_mul (by positivity)]
        simp only [z, Bool.false_eq_true, ↓reduceIte]; omega
      · refine ⟨true, Finset.mem_univ _, ne_of_gt ?_⟩
        rw [spill, low_val, ← Int.add_one_le_iff, Int.le_ediv_iff_mul_le (by positivity),
          ← Nat.cast_pow]
        simp only [z, ↓reduceIte]; omega
  · refine (Law.prob_le_one ..).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have g : (q:ℝ)^a ≤ r := by exact_mod_cast hr
    linarith [show (0:ℝ) ≤ r by positivity]

private theorem increment_iff (x : DigitRing n) :
    ((x+1).val + q^n = x.val + 1 ↔ x = -1) ∧
    ((x+1).val = x.val + 1 ∨ (x+1).val + q^n = x.val + 1) := by
  have e : (x+1).val = (x.val + 1) % q^n := by
    simpa using ZMod.val_natCast (q^n) (x.val+1)
  rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero]
  obtain h | h := lt_or_eq_of_le (Nat.succ_le_of_lt (ZMod.val_lt x))
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · change x.val + 1 = _ at h
    rw [h, Nat.mod_self] at e
    omega

theorem collision (h : n = a+b) (y : DigitRing b) :
    (unif (DigitRing n)).prob (fun x => cut a b x = y) = ((q:ℝ)^b)⁻¹ := by
  rw [← Law.prob_map _ _ (· = y), map_top h, Law.prob_eq_weight, weight_unif, Nat.card_zmod,
    Nat.cast_pow]

theorem buffers : BufferResults where
  borrow_identity := borrowed
  predict hh x y := predict_borrow hh x y
  top_collision hh y := collision (by omega) _
  edge_prob := edge_prob
  crossing := by
    intro n k hk r z hz x hc
    by_contra he
    have e := cut_spill (show n = k + (n-k) by omega) x z
    rw [near_spill hk hz he, Int.cast_zero, add_zero] at e
    apply hc
    rw [← cut_top_val (m:=n-k) (by omega), ← cut_top_val (m:=n-k) (by omega), e]
  increment_cases x := (increment_iff x).2
  increment h := by
    simp_rw [fun x => (increment_iff x).1]
    rw [Law.prob_eq_weight, weight_unif, Nat.card_zmod, Nat.cast_pow]

end DigitRing

theorem BufferClaim.of_prerequisites : BufferClaim :=
  DigitRing.buffers

namespace ThermalShift

variable [Digit] {ι Ω X Y : Type}

section
variable [Alphabet Ω] [Alphabet X] [Alphabet Y]
open scoped Alphabet

/-- Uniform-law preserving. -/
def Fair (f : Ω → X) := (unif Ω).map f = unif X

theorem Fair.then {f : Ω → X} {g : X → Y} (h : Fair f) (i : Fair g) :
    Fair (fun a => g (f a)) := by
  unfold Fair at *
  rw [← Law.map_map, h, i]

theorem fair (e : Ω ≃ X) : Fair e := map_unif e

theorem fair_fst : Fair (Prod.fst : X × Y → X) := by
  rw [Fair, unif_prod, Law.map_fst_prod]

theorem fair_snd : Fair (Prod.snd : X × Y → Y) := by
  rw [Fair, unif_prod, Law.map_snd_prod]

theorem fair_eval [Finite ι] (U : ι → Type) [∀ i, Alphabet (U i)] (i : ι) :
    Fair (fun a : ∀ j, U j => a i) := by
  classical
  exact (fair (Equiv.piSplitAt i U)).then fair_fst

theorem Fair.prob {f : Ω → X} (h : Fair f) (p : X → Prop) :
    (unif Ω).prob (fun a => p (f a)) = (unif X).prob p := by
  rw [← Law.prob_map, h]

end

/-! ## Drift entropy -/

abbrev headWord (k : ℤ) {J : Region} (x : Word J) : Word (J.high k) :=
  (Word.split (J.cut k) x).2

/-- Motion d (add d to the label) is small modulo full period. -/
def Drift {J : Region} (r : ℝ) (d : Word J) : Prop :=
  ∃ z : ℤ, d = ↑z ∧ tick J.lo * |(z:ℝ)| ≤ r

abbrev head (k : ℤ) {B : DigitBand ι} (x : Labels B) :=
  ((B.cut (fun _ => k)).split x).2

def DriftAlong {B : DigitBand ι} (r : ℝ) (d : Labels B) : Prop :=
  ∀ i, Drift r (d i)

section
variable {J : Region} {r s : ℝ} {d : Word J}

theorem Drift.mono (h : Drift r d) (g : r ≤ s) : Drift s d :=
  h.imp fun _ e => ⟨e.1, e.2.trans g⟩

theorem Drift.zero (hr : 0 ≤ r) : Drift r (0 : Word J) :=
  ⟨0, by simp, by simpa⟩

theorem Drift.neg (h : Drift r d) : Drift r (-d) := by
  obtain ⟨z, rfl, h⟩ := h
  exact ⟨-z, by simp, by simpa⟩

theorem Drift.add {e : Word J} (h : Drift r d) (g : Drift s e) :
    Drift (r+s) (d+e) := by
  obtain ⟨z,rfl,h⟩ := h
  obtain ⟨w,rfl,g⟩ := g
  refine ⟨z+w, by simp, le_trans ?_ (add_le_add h g)⟩
  rw [Int.cast_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (tick_pos _).le

theorem drift_xy {x y : Word J} (g : |x.xy - y.xy| ≤ r) : Drift r (x-y) := by
  refine ⟨↑x.val - ↑y.val, by simp, ?_⟩
  push_cast
  rwa [Word.xy, Word.xy, ← mul_sub, abs_mul, abs_of_pos (tick_pos _)] at g

theorem head_xy {k : ℤ} {x y : Word J}
    (g : headWord k x = headWord k y) : |x.xy - y.xy| ≤ tick k := by
  rw [← Word.split_xy (J.cut k) x, ← Word.split_xy (J.cut k) y]
  unfold headWord at g
  rw [g, add_sub_add_right_eq_sub]
  generalize (Word.split _ x).1 = a
  generalize (Word.split _ y).1 = b
  by_cases h : J.lo ≤ k
  · refine le_trans ?_ (tick_strict.monotone (show (J.low k).hi ≤ k by rw [Region.low_hi]; omega))
    rw [abs_le]
    constructor
    · linarith [a.xy_nonneg, b.xy_lt]
    · linarith [b.xy_nonneg, a.xy_lt]
  · have := Word.tiny (J := J.low k) ((Region.len_zero _).mpr (by rw [Region.low_hi, Region.low_lo]; omega))
    rw [Subsingleton.elim a b, sub_self, abs_zero]
    exact (tick_pos _).le

theorem tick_window {k : ℤ} (hk : k ≤ J.hi) :
    tick k ≤ tick J.lo * Digit.val ^ (J.low k).len := by
  rw [← Region.low_lo J k, (J.low k).tick_len]
  exact tick_strict.monotone (by rw [Region.low_hi]; omega)

abbrev trit := Set.Icc (-1:ℤ) 1

theorem drifter (k : ℤ) (hr : 0 ≤ r) (h : r ≤ tick k) :
    ∃ edge : Word J → Prop,
      (unif _).prob edge ≤ 2 * (r / tick k) ∧
      ∀ x y : Word J, Drift r (y-x) →
        ∃ s : trit,
          headWord k y - headWord k x = (s.val : ℤ) ∧
          (¬ edge x → headWord k y - headWord k x = 0) := by
  by_cases hk : k ≤ J.hi
  swap
  · have : Subsingleton (Word (J.high k)) :=
      Word.tiny ((Region.len_zero _).mpr (by rw [Region.high_lo, Region.high_hi]; have := J.le; omega))
    refine ⟨fun _ => False, ?_, fun _ _ _ => ⟨⟨0, by simp⟩, Subsingleton.elim .., fun _ =>
      Subsingleton.elim ..⟩⟩
    apply le_trans (not_lt.mp <| mt (Law.prob_pos ..).mp fun ⟨_,_,bad⟩ => bad)
    have := tick_pos k
    positivity
  let a := (J.low k).len
  have ha : a ≤ J.len := Region.len_mono (J.low_le k)
  let n := ⌊r / tick J.lo⌋₊
  have hlo := tick_pos J.lo
  refine ⟨DigitRing.nearEdge a n, (DigitRing.edge_prob ha n).trans ?_, ?_⟩
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have := Digit.prime.pos
    rw [div_le_div_iff₀ (by positivity) (tick_pos _)]
    calc
      _ ≤ (n:ℝ) * (tick J.lo * Digit.val^a) :=
        mul_le_mul_of_nonneg_left (tick_window hk) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hlo).mp (Nat.floor_le (by positivity)))
          (by positivity)
  · rintro x y ⟨z,he,hz⟩
    have e : headWord k y - headWord k x = DigitRing.spill (DigitRing.low ha x) z := by
      rw [sub_eq_iff_eq_add'.mp he, sub_eq_iff_eq_add']
      exact DigitRing.cut_spill (J.cut k).1 _ _
    have zn : |z| ≤ (n : ℤ) := by
      have : z.natAbs ≤ n :=
        Nat.le_floor ((le_div_iff₀' hlo).mpr (by simpa using hz))
      simpa using (Int.ofNat_le.mpr this)
    refine ⟨⟨DigitRing.spill _ z, ?_⟩, e, fun g => ?_⟩
    · apply abs_le.mp
      apply DigitRing.spill_small
      have := le_of_mul_le_mul_left (hz.trans (h.trans (tick_window hk))) hlo
      exact_mod_cast this
    · rw [e, DigitRing.near_spill ha zn g, Int.cast_zero]

theorem drift_entropy [Alphabet Ω] (k : ℤ) {f g : Ω → Word J} (hf : Fair f)
    (h : ∀ a, Drift r (g a - f a)) (hr : 0 ≤ r) (h' : r ≤ tick k) :
    shannon (fun a => headWord k (g a) - headWord k (f a)) ≤
      mist (2 * (r / tick k)) (width trit) := by
  obtain ⟨edge, cost, str⟩ := drifter (J := J) k hr h'
  choose s form zero using fun a => str _ _ (h a)
  rw [← due_const ()]
  refine due_mist s (fun a => edge (f a)) (by rwa [hf.prob]) ?_ ?_
  · intro a b _ va vb
    rw [zero a va, zero b vb]
  · intro a b _ _ _ e
    rw [form a, form b, e]

end

def hail (ι : Type) (p : ℝ) : ℝ := Nat.card ι * mist (2*p) (width trit)

omit [Digit] in
theorem hail_nonneg (ι : Type) (p : ℝ) : 0 ≤ hail ι p := by
  unfold hail mist
  have := width_nonneg trit
  positivity

variable {B : DigitBand ι} {r s : ℝ}

theorem DriftAlong.zero (hr : 0 ≤ r) : DriftAlong r (0 : Labels B) := fun _ => Drift.zero hr

theorem DriftAlong.mono {d : Labels B} (h : DriftAlong r d) (g : r ≤ s) : DriftAlong s d :=
  fun i => (h i).mono g

theorem DriftAlong.neg {d : Labels B} (h : DriftAlong r d) : DriftAlong r (-d) :=
  fun i => (h i).neg

theorem DriftAlong.add {d e : Labels B} (h : DriftAlong r d) (g : DriftAlong s e) :
    DriftAlong (r+s) (d+e) :=
  fun i => (h i).add (g i)

theorem head_drift {x y : Labels B} {k : ℤ} (h : head k x = head k y) :
    DriftAlong (tick k) (x-y) :=
  fun i => drift_xy (head_xy (congrFun h i))

variable [Finite ι] [Alphabet Ω]

theorem hail_bound {f g : Ω → Labels B} (hf : Fair f)
    {k : ℤ} (hr : 0 ≤ r) (h' : r ≤ tick k)
    (h : ∀ a, DriftAlong r (g a - f a)) :
    shannon (fun a => head k (g a) - head k (f a)) ≤ hail ι (r / tick k) := by
  cases nonempty_fintype ι
  apply (Law.H_pi_le ..).trans
  rw [hail, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  exact drift_entropy k (g := fun a => g a i) (hf.then (fair_eval _ i)) (fun a => h a i) hr h'

open scoped Alphabet in
theorem hail_predict {f : Ω → Labels B} (hf : Fair f) (key : Ω → X)
    {k : ℤ} (hr : 0 ≤ r) (h' : r ≤ tick k)
    (h : ∀ a b, key a = key b → DriftAlong r (f a - f b)) :
    due key (fun a => head k (f a)) ≤ hail ι (r / tick k) := by
  let pick := Function.invFun key
  refine le_trans ?_ (hail_bound (g := fun a => f (pick (key a))) hf hr h'
    (fun a => h _ _ (Function.invFun_eq ⟨a,rfl⟩)))
  apply due_via
  intro a b e d
  rw [e] at d
  exact sub_right_inj.mp d

end ThermalShift
end OAI.NumberTheory.Transcendence.PeriodBounds
