module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Price
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Pascal
import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Moment
import Mathlib.RingTheory.Binomial

/-!
# Cutting derivative clocks

A tropical approach to extracting copy labels, for the seed's
initial-stage degeneration (P6 §i9).

A shifted divided derivative here is
`u^e ∂^[h+e]`; the argument is applied after the seed has been shown
to simulate a family of such operators. On a long clock the operator is
supported on a single diagonal. Put convex quadratic weights on the
input/output legs (one negated) so the total weight peaks near a chosen
diagonal entry. Using a few consecutive orders e, isolate that entry
from all its higher-weight competitors by a binomial identity.

Ultimately, via a degeneration to a face, this gives **blocks**:
inside a block any matrix unit can be selected. We target a tensor with three labels:
the block repeated at A,B,C; and two within-block indices (the column
sent from A to B, the row sent from B to C).

The isolation here is only used to certify degenerations.
There is no need for the choices to respect height, parametric
complexity or rationality bounds. We'll exploit these choices by
price *obstruction*, without ever storing them for later use.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Shape

/-! ## The cutting identity -/

/-- A linear combination on diagonal h that singles out row k among
it and the next d rows. -/
theorem cut_identity (h k d : ℕ) :
    ∃ w : Fin (d+1) → ℂ, ∀ y : ℕ, k ≤ y → y ≤ k+d →
    (∑ e : Fin (d+1), w e * op (0 : ℂ) (h+e) e y (y+h)) =
      if y = k then 1 else 0 := by
  let r := -(k : ℂ) - 1
  let v : ℂ := ↑((k+h).choose h) * Ring.choose (-1 : ℂ) d
  refine ⟨fun e => v⁻¹ * ↑((h+e.val).choose h) * Ring.choose r (d-e), ?_⟩
  intro y hy hyd
  have cut : Ring.choose (y+r) d = if y = k then Ring.choose (-1 : ℂ) d else 0 := by
    split
    next h => rw [h, show (k : ℂ) + r = -1 by dsimp [r]; ring]
    next h =>
      have hr : (y : ℂ) + r = ↑(y-k-1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ y-k), Nat.cast_sub hy]
        dsimp [r]
        push_cast
        ring
      rw [hr, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hv : v ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') ?_
    rw [Ring.choose_neg, show 1 + (d:ℂ) - 1 = d by ring, Ring.choose_natCast]
    simp [smul_eq_zero_iff_eq]
  calc
    _ = v⁻¹ * (↑((y+h).choose h) * Ring.choose (y+r) d) := by
      rw [Ring.add_choose_eq _ (Commute.all ..),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
      simp only [Ring.choose_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hn := Nat.choose_mul (n := y+h) (Nat.le_add_right h e.val)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hn
      have hc := congrArg (Nat.cast (R := ℂ)) hn
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      rw [op_zero, ite_eq_left (by omega), ← mul_assoc (↑((y+h).choose h) : ℂ), ← hc]
      ring
    _ = _ := by
      rw [cut]
      split
      next he =>
        subst y
        exact inv_mul_cancel₀ hv
      next => simp

/-! ## Blocks -/

namespace Cut

/-- Block b uses inputs in the (b+1)st interval of length (s+1)t. -/
def input (s t b j : ℕ) : ℕ := (b+1) * ((s+1)*t) + j

/-- Outputs in the bth interval of length st. -/
def output (s t b j : ℕ) : ℕ := b * (s*t) + j

def offset (s t b j l : ℕ) : ℕ := input s t b j - output s t b l

def budget (s t : ℕ) : ℕ := 4 * (s+1)^2 * t

variable {s t b j l : ℕ}

theorem input_lt (hj : j < s*t) : input s t b j < (b+2) * ((s+1)*t) := by
  rw [input, show b+2 = (b+1)+1 by omega, Nat.succ_mul (b+1)]
  exact Nat.add_lt_add_left (hj.trans_le (Nat.mul_le_mul_right t (Nat.le_succ _))) _

theorem output_lt (hj : j < s*t) : output s t b j < (b+1)*(s*t) := by
  rw [output, Nat.succ_mul b]
  omega

theorem preceding (hl : l < s*t) : output s t b l < input s t b j :=
  (output_lt hl).trans_le (by unfold input; rw [Nat.succ_mul s, mul_add]; omega)

theorem add_offset (hl : l < s*t) :
    output s t b l + offset s t b j l = input s t b j :=
  Nat.add_sub_cancel' (preceding hl).le

theorem offset_le (hj : j < s*t) : offset s t b j l ≤ b*t + 2*(s+1)*t := by
  rw [offset, output]
  refine Nat.sub_le_iff_le_add.mpr ((input_lt hj).le.trans ?_)
  rw [← add_assoc _ (b * _) l]
  change _ ≤ b*t + 2*(s+1)*t + b*(s*t) + l
  apply le_trans _ (Nat.le_add_right _ l)
  exact le_of_eq (by ring)

private theorem pair_inj {b' j' n : ℕ} (hj : j < n) (hj' : j' < n)
    (e : b*n + j = b'*n + j') : b = b' ∧ j = j' := by
  rcases lt_trichotomy b b' with h|h|h
  · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  · subst b'; omega
  · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega

theorem input_inj {b' j' : ℕ} (hj : j < s*t) (hj' : j' < s*t)
    (e : input s t b j = input s t b' j') : b = b' ∧ j = j' := by
  have hm := Nat.mul_le_mul_right t (Nat.le_succ s)
  obtain ⟨h, k⟩ := pair_inj (hj.trans_le hm) (hj'.trans_le hm) e
  exact ⟨Nat.succ.inj h, k⟩

theorem output_inj {b' j' : ℕ} (hj : j < s*t) (hj' : j' < s*t)
    (e : output s t b j = output s t b' j') : b = b' ∧ j = j' :=
  pair_inj hj hj' e

def inWeight (s i : ℕ) : ℝ := s * (i : ℝ)^2

def outWeight (s k : ℕ) : ℝ := -((s : ℝ)+1) * (k : ℝ)^2

def score (s i k : ℕ) : ℝ := inWeight s i + outWeight s k

/-- Along a diagonal, the score is a concave quadratic. Its superlevel
set at our selected entry lies within the cutting window. -/
theorem score_window (hj : j < s*t) (hl : l < s*t) {x y : ℕ}
    (he : x = y + offset s t b j l)
    (hscore : score s (input s t b j) (output s t b l) ≤ score s x y) :
    output s t b l ≤ y ∧ y ≤ output s t b l + budget s t := by
  let i := input s t b j
  let k := output s t b l
  let gap : ℝ := (s:ℝ)*i - ((s:ℝ)+1)*k
  have bounds : 0 ≤ gap ∧ 2*gap ≤ budget s t := by
    have hj' : (j:ℝ) ≤ (s:ℝ)*t := by exact_mod_cast hj.le
    have hl' : (l:ℝ) ≤ (s:ℝ)*t := by exact_mod_cast hl.le
    dsimp only [gap, i, k, input, output, budget]
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ s+1),
        show (0:ℝ) ≤ (s:ℝ)*j by positivity]
    · linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) s),
        show (0:ℝ) ≤ ((s:ℝ)+1)*l by positivity,
        show (0:ℝ) ≤ (s:ℝ)*t by positivity, Nat.cast_nonneg (α := ℝ) t]
  have he' : (x:ℝ) = i + ((y:ℝ)-k) := by
    have he0 : k + offset s t b j l = i := add_offset hl
    rw [he, ← he0]
    push_cast
    ring
  have pow : ((y:ℝ)-k-gap)^2 ≤ gap^2 := by
    change score s i k ≤ _ at hscore
    unfold score inWeight outWeight at hscore
    rw [he'] at hscore
    dsimp only [gap]
    linarith only [hscore]
  obtain ⟨lo, hi⟩ := abs_le.mp ((sq_le_sq.mp pow).trans_eq (abs_of_nonneg bounds.1))
  have hlo : (k:ℝ) ≤ y := by linarith only [lo]
  have hhi : (y:ℝ) ≤ (k:ℝ) + budget s t := by linarith only [hi, bounds.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

abbrev Choices (s t : ℕ) := Fin (budget s t + 1)

/-- Single-entry selection among all entries at least as heavy. -/
theorem isolate (b : ℕ) (hj : j < s*t) (hl : l < s*t) :
    ∃ w : Choices s t → ℂ, ∀ x y,
    score s (input s t b j) (output s t b l) ≤ score s x y →
    (∑ e, w e * op (0 : ℂ) (offset s t b j l + e) e y x) =
      if x = input s t b j ∧ y = output s t b l then 1 else 0 := by
  obtain ⟨w, hw⟩ := cut_identity (offset s t b j l) (output s t b l) (budget s t)
  refine ⟨w, fun x y hxy => ?_⟩
  have eq : output s t b l + offset s t b j l = input s t b j := add_offset hl
  by_cases h : x = y + offset s t b j l
  · obtain ⟨lo, hi⟩ := score_window hj hl h hxy
    rw [h, hw y lo hi]
    split
    · rw [ite_eq_left (by constructor <;> omega)]
    · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero (fun _ _ => by rw [op_zero, ite_eq_right (by omega), mul_zero])

end Cut

/-! ## Simultaneous cuts -/

abbrev blockShape (M J : Type) [Fintype M] [Fintype J] : Shape where
  W := Unit
  A := M × J
  B := M × J × J
  C := M × J

open Classical in
def block (M J : Type) [Fintype M] [Fintype J] (x : (blockShape M J).Idx) : ℂ :=
  let p := x.2.2.1
  if x.2.1 = (p.1, p.2.1) ∧ x.2.2.2 = (p.1, p.2.2) then 1 else 0

/-- A selection of blocks across simultaneous clocks. `M` indexes a
collection of block-tuples; `J` gives an inner-index tuple that fits
in each. -/
structure Cuts (ι M J : Type) where
  s : ℕ
  t : ι → ℕ
  name : M → ι → ℕ
  inner : J → ι → ℕ
  name_inj : Function.Injective name
  inner_inj : Function.Injective inner
  inner_lt : ∀ j u, inner j u < s * t u

namespace Cuts

variable {ι M J : Type} (D : Cuts ι M J)

def input (x : M × J) (u : ι) : ℕ :=
  Cut.input D.s (D.t u) (D.name x.1 u) (D.inner x.2 u)

def output (x : M × J) (u : ι) : ℕ :=
  Cut.output D.s (D.t u) (D.name x.1 u) (D.inner x.2 u)

def offset (m : M) (j l : J) (u : ι) : ℕ :=
  Cut.offset D.s (D.t u) (D.name m u) (D.inner j u) (D.inner l u)

abbrev Choices := (u : ι) → Cut.Choices D.s (D.t u)

theorem offset_le (m : M) (j l : J) (u : ι) :
    D.offset m j l u ≤ D.name m u * D.t u + 2*(D.s+1)*D.t u :=
  Cut.offset_le (D.inner_lt ..)

theorem input_inj : Function.Injective D.input := by
  intro x y h
  have hp (u) := Cut.input_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))

theorem output_inj : Function.Injective D.output := by
  intro x y h
  have hp (u) := Cut.output_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))

variable [Fintype ι]

def matrix (m : M) (j l : J) (e : D.Choices) (x y : M × J) : ℂ :=
  ∏ u : ι, op 0 (D.offset m j l u + e u) (e u) (D.output y u) (D.input x u)

def score (x y : M × J) : ℝ :=
  ∑ u, Cut.score D.s (D.input x u) (D.output y u)

open Classical in
theorem isolate [DecidableEq ι] (m : M) (j l : J) :
    ∃ w : D.Choices → ℂ, ∀ x y,
    D.score (m,j) (m,l) ≤ D.score x y →
    ∑ e, w e * D.matrix m j l e x y = if x = (m,j) ∧ y = (m,l) then 1 else 0 := by
  choose w hw using fun u => Cut.isolate (D.name m u) (D.inner_lt j u) (D.inner_lt l u)
  refine ⟨fun e => ∏ u, w u (e u), fun x y h => ?_⟩
  let v (u) := ∑ e, w u e *
    op (0 : ℂ) (D.offset m j l u + e) e (D.output y u) (D.input x u)
  have hv (u) (hu :
      Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
        Cut.score D.s (D.input x u) (D.output y u)) :
      v u = if D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u then 1 else 0 :=
    hw u _ _ hu
  have total : (∑ e, (∏ u, w u (e u)) * D.matrix m j l e x y) = ∏ u, v u := by
    simp only [matrix, v, Fintype.prod_sum, Finset.prod_mul_distrib]
  dsimp only
  rw [total]
  split
  next e =>
    obtain ⟨rfl, rfl⟩ := e
    exact Finset.prod_eq_one (fun u _ => (hv u le_rfl).trans (ite_eq_left ⟨rfl, rfl⟩))
  next e =>
    by_contra hn
    have hn' (u) := Finset.prod_ne_zero_iff.mp hn u (Finset.mem_univ _)
    have tight (u : ι) (hu :
        Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
          Cut.score D.s (D.input x u) (D.output y u)) :
        D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u := by
      by_contra he
      exact hn' u ((hv u hu).trans (ite_eq_right he))
    have all_le : ∀ u ∈ Finset.univ,
        Cut.score D.s (D.input x u) (D.output y u) ≤
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) := by
      intro u _
      by_cases hu :
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
            Cut.score D.s (D.input x u) (D.output y u)
      · obtain ⟨h1,h2⟩ := tight u hu
        rw [h1,h2]
      · exact (lt_of_not_ge hu).le
    have all_eq := (Finset.sum_eq_sum_iff_of_le all_le).mp ((Finset.sum_le_sum all_le).antisymm h)
    have hall (u) := tight u (all_eq u (Finset.mem_univ _)).ge
    exact e ⟨D.input_inj (funext fun u => (hall u).1), D.output_inj (funext fun u => (hall u).2)⟩

variable [Fintype M] [Fintype J]

theorem deg_block {X : Shape} {T : X.Idx → ℂ} (w : X.W)
    (inlet : M × J → X.A) (outlet : M × J → X.C)
    (simulate : ∀ m j l e, ∃ a : X.B → ℂ, ∀ x y,
      ∑ b, a b * T (w, inlet x, b, outlet y) = D.matrix m j l e x y) :
    Deg T (block M J) := by
  classical
  choose a ha using simulate
  choose c hc using fun m j l => D.isolate m j l
  let h : (blockShape M J).B → X.B → ℂ :=
    fun p b => ∑ e, c p.1 p.2.1 p.2.2 e * a p.1 p.2.1 p.2.2 e b
  let V (z : (blockShape M J).Idx) :=
    ∑ b, h z.2.2.1 b * T (w, inlet z.2.1, b, outlet z.2.2.2)
  have hr : Res T V := res_combine_B (fun _ => w) inlet h outlet (fun _ => rfl)
  let wa (x : M × J) := ∑ u, Cut.inWeight D.s (D.input x u)
  let wc (y : M × J) := ∑ u, Cut.outWeight D.s (D.output y u)
  have val (x y : M × J) : wa x + wc y = D.score x y := by
    rw [score]
    exact Finset.sum_add_distrib.symm
  let limit (p : M × J × J) := D.score (p.1, p.2.1) (p.1, p.2.2)
  have reach (z : (blockShape M J).Idx) (hz : limit z.2.2.1 ≤ wa z.2.1 + wc z.2.2.2) :
      V z = block M J z := by
    rw [val] at hz
    simp only [V, h, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ha]
    exact hc z.2.2.1.1 z.2.2.1.2.1 z.2.2.1.2.2 _ _ hz
  apply hr.deg.trans
  refine deg_face wa wc limit ?_ ?_
  · intro z hn
    have hz : wa z.2.1 + wc z.2.2.2 = limit z.2.2.1 := by
      unfold block at hn
      dsimp only at hn
      split at hn
      next hz => rw [val, hz.1, hz.2]
      next => contradiction
    exact ⟨hz, reach z hz.ge⟩
  · intro z hz hn
    exact lt_of_not_ge fun hge => hn ((reach z hge).trans hz)

end Cuts

/-! ## Passing a triple label through a triple label

A catalyst inequality connecting three-way and two-way labels. Here
we use the term catalyst simply for a resource spent in obtaining a
clean target; it need not be restored.
-/

namespace Triple

abbrev shape (M : Type) [Fintype M] : Shape where
  W := Unit
  A := M
  B := M
  C := M

open Classical in
def tensor (M : Type) [Fintype M] (x : (shape M).Idx) : ℂ :=
  if x.2.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 then 1 else 0

variable (M K : Type) [Fintype M] [Fintype K]

open OAI.NumberTheory.Transcendence.Tensor (bits)

theorem gather_eq : (shape M).gather = 21 * bits M := by
  change 20 * bits Unit + bits M + 20 * bits M = _
  rw [Tensor.bits_subsingleton]
  ring

private theorem joint_sum
    (f : ((shape M).prod (catalystShape K)).Idx → ℂ) :
    ∑ z, tmul (tensor M) (catalyst K) z * f z =
      ∑ i : M, ∑ j : K, f (((), j), (i, j), (i, j), (i, ())) := by
  classical
  rw [Shape.sum_pair]
  simp only [tmul_pair, tensor, catalyst, Fintype.sum_prod_type, ite_and]
  simp [ite_mul]
  rfl

private def flow {n : ℕ} (g : Fin n → ℂ) (x : (freightShape (Fin n) Unit (Fin n)).Idx) : ℂ :=
  if x.2.1 = x.2.2.1.1 then pascal (g x.2.1) x.2.2.2.2 x.1 else 0

variable {M K}

private theorem res_flow {n : ℕ} (g : Fin n → ℂ)
    (addend : M → Fin n → K) (hinj : ∀ i, Function.Injective (addend i))
    (enc : Fin n → M → ℂ) (dec : Fin n → K → ℂ)
    (h : ∀ a b c : Fin n, ∑ i, enc a i * dec b (addend i c) = pascal (g c) a b) :
    Res (tmul (tensor M) (catalyst K)) (flow g) := by
  classical
  refine ⟨Local.mk (fun x w => dec w x.2)
    (fun x a => if x.2 = addend x.1 a then 1 else 0)
    (fun x b => if x.2 = addend x.1 b.1 then 1 else 0)
    (fun x c => enc c.2 x.1), ?_⟩
  funext x
  rw [act, joint_sum]
  simp only [Local.kernel, Local.w_mk, Local.a_mk, Local.b_mk, Local.c_mk]
  by_cases e : x.2.1 = x.2.2.1.1
  · simp [flow, e, mul_ite, ite_mul]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · simp [flow, e, mul_ite, ite_mul, (hinj _).eq_iff, Ne.symm e]

open Filter Topology

private theorem deg_of_flow {n : ℕ}
    (h : ∀ z : ℂ, z ≠ 0 → Res (tmul (tensor M) (catalyst K))
      (flow (fun a : Fin n => z * (a.val : ℂ)))) :
    Deg (tmul (tensor M) (catalyst K)) (freight (Fin n) Unit (Fin n)) := by
  let f (z : ℂ) := flow (fun a : Fin n => z * (a.val : ℂ))
  have hc : Continuous f := by
    refine continuous_pi fun x => ?_
    dsimp only [f, flow]
    split
    · unfold pascal; fun_prop
    · exact continuous_const
  have he : freight (Fin n) Unit (Fin n) = f 0 := by
    funext x
    simp [freight, f, flow, pascal_zero, Fin.ext_iff, ite_and, eq_comm]
  rw [he]
  exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (b := 𝓝[≠] (0 : ℂ))
    (mem_of_superset self_mem_nhdsWithin fun z hz => h z hz)

open Moment in
/-- ABC label plus WAB label can produce two wires, AB and WC.

On the label sets 0,...,n−1 and 0,...,2n−1, impose at A and B that
the latter label is the former plus an offset 0,...,n−1. The offset
is shared at A and B, giving one wire.

At C and W we see a position and its translation, so we can again
use the moment-code degeneration (as in the bridge). This yields a
second wire, WC.
-/
theorem deg_catalyst (M : Type) [Fintype M] :
    Deg (tmul (tensor M) (catalyst (Fin (2 * Fintype.card M))))
      (freight (Fin (Fintype.card M)) Unit (Fin (Fintype.card M))) := by
  let n := Fintype.card M
  let e : M ≃ Fin n := Fintype.equivFin M
  let r (x : M) := ((e x).val : ℂ)
  let t (y : Fin (2*n)) := (y.val : ℂ)
  let addend (x : M) (c : Fin n) : Fin (2*n) := ⟨(e x).val + c.val, by omega⟩
  have rinj : Function.Injective r :=
    fun _ _ he => e.injective (Fin.ext (Nat.cast_inj.mp he))
  have hinj (x) : Function.Injective (addend x) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine deg_of_flow fun z hz =>
    res_flow _ addend hinj (fun a i => encoder n r z i a) (fun b j => decoder n t z b j) ?_
  intro a b c
  have hg (x : M) : t (addend x c) = r x + (c.val : ℂ) := Nat.cast_add ..
  have mv := via_send (n := n) (dest := fun x => addend x c) le_rfl rinj hg hz
  rw [mul_send] at mv
  have h := Matrix.ext_iff.mpr mv b a
  rw [Matrix.transpose_apply, translateMat_eq_pascal, Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end Triple

open OAI.NumberTheory.Transcendence.Tensor (bits bits_congr bits_prod)

/-- Fee for an ABC label of alphabet M.

The price budget for `Starts` is the cost of gathering (at B) plus
a catalyst price minus a loss. For ABC we want loss about
`0.555γ * bits M`. Since we can degenerate ABC plus WAB
(catalyst) to AB plus WC, we only have to cover the shortfall of
the new target price `41 * bits M` from the sum of

* the old gathering cost `21 * bits M`, and
* the catalyst payment `(20 + 0.555γ) * (bits M + 1)`
  (using a label one bit larger).

This move is the reason we work with an alphabet up to the
entire joint block tuple, not paying the extra bit for each of
the separate blocks.
-/
def catalystFee (L : ℕ) (M : Type) : ℝ :=
  0.555 * Pace.bend L * (bits M + 1) + 20

namespace Triple

variable (M : Type) [Fintype M]

private theorem bits_double [Nonempty M] :
    bits (Fin (2 * Fintype.card M)) = bits M + 1 := by
  have e : Fintype.card (Fin (2 * Fintype.card M)) = Fintype.card (M × Bool) := by
    simp [mul_comm]
  rw [bits_congr (Fintype.equivOfCardEq e), bits_prod, Tensor.bits_bool]

theorem starts (L : ℕ) [Nonempty M] {size : ℝ}
    (hs : (2 * (Fintype.card M : ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (tensor M) size (catalystFee L M) := by
  have hM : 1 ≤ 2 * (Fintype.card M : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast Fintype.card_pos (α := M))
  have hs0 : 0 ≤ size := Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hM).trans hs)
  have : Nonempty (Fin (Fintype.card M)) := ⟨⟨0, Fintype.card_pos⟩⟩
  refine ⟨_, _, _, passive_catalyst _ _ hs0 ?_, _, _, ?_, full_freight .., ?_, deg_catalyst M⟩
  · rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact (pow_le_pow_right₀ hM (by decide : 3 ≤ 4)).trans hs
  · apply fits_freight
    rw [Fintype.card_fin, Fintype.card_unit, Nat.cast_one, mul_one, ← sq, ← pow_mul]
    apply le_trans _ hs
    exact pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num)) 4
  · rw [gather_eq, gather_freight, Tensor.bits_subsingleton Unit,
      ← bits_congr (Fintype.equivFin M), bits_double, catalystFee]
    exact le_of_eq (by ring)

end Triple

/-! ## Block valuation -/

section
variable (M J : Type) [Fintype M] [Fintype J]

theorem gather_block :
    (blockShape M J).gather = 21 * bits (M × J) := by
  change 20 * bits Unit + bits (M × J) + 20 * bits (M × J) = _
  rw [Tensor.bits_subsingleton]
  ring

theorem res_unblock :
    Res (block M J) (tmul (Triple.tensor M) (freight J J Unit)) := by
  refine res_pull (fun _ => ()) id (fun b => b) (fun c => (c.1, c.2.1)) ?_
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨a,i⟩, ⟨b,j,k⟩, c,l, ⟨⟩⟩
  simp [tmul, Triple.tensor, Shape.split, freight, block]
  split_ifs <;> grind

theorem starts_block [Nonempty M] [Nonempty J] (L : ℕ) {size : ℝ}
    (hs : (2 * (Fintype.card (M × J) : ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (block M J) (2 * size) (catalystFee L M) := by
  rw [Fintype.card_prod, Nat.cast_mul] at hs
  have hm : 1 ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hj : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hsJ : (Fintype.card J : ℝ)^4 ≤ Real.exp size := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hs
    exact (le_mul_of_one_le_left (by positivity) hm).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs0 : 0 ≤ size := Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hj).trans hsJ)
  have st : Starts L (Triple.tensor M) size (catalystFee L M) := by
    refine Triple.starts M L (le_trans ?_ hs)
    gcongr
    exact le_mul_of_one_le_right (by positivity) hj
  have sj : Starts L (freight J J Unit) size 0 :=
    Starts.of_full (full_freight ..) hs0 (fits_freight _ _ _ (by
      rw [Fintype.card_unit, Nat.cast_one, mul_one, ← sq, ← pow_mul]; exact hsJ))
  rw [two_mul]
  refine (st.prod sj).of_deg (res_unblock ..).deg ?_
  rw [gather_block, gather_prod st.nonempty sj.nonempty, Triple.gather_eq, gather_freight,
    Tensor.bits_subsingleton Unit, bits_prod]
  exact le_of_eq (by ring)

end

namespace Cuts

variable {ι M J : Type} [Fintype ι] [Fintype M] [Fintype J] [Nonempty M] [Nonempty J]
    (D : Cuts ι M J)

/-- Cutting criterion for a clock tensor to be a good starting
resource, given

* that the selected input and output blocks fit among the indices,
* simulation of an operator family,
* height-budget room for a polynomial in the input dimension,
* a loss allowance covering the catalyst fee and the bits lost in
  trimming to the selected block rows and columns.
-/
theorem starts (L : ℕ) {X : Shape} {T : X.Idx → ℂ} (w : X.W)
    (inCode : X.A → ι → ℕ) (outCode : X.C → ι → ℕ)
    (hin : ∀ x, ∃ a, inCode a = D.input x)
    (hout : ∀ y, ∃ c, outCode c = D.output y)
    (sim : ∀ m j l (e : D.Choices), ∃ f : X.B → ℂ, ∀ a c,
      ∑ b, f b * T (w, a, b, c) =
        ∏ u, op 0 (D.offset m j l u + e u) (e u) (outCode c u) (inCode a u))
    {size loss : ℝ}
    (hs : (2 * (Fintype.card X.A : ℝ)) ^ 4 ≤ Real.exp (size / 2))
    (hl : X.gather - loss ≤ 21 * bits (M × J) - catalystFee L M) :
    Starts L T size loss := by
  choose inlet hi using hin
  choose outlet ho using hout
  have card := Fintype.card_le_of_injective inlet
    (fun x y h => D.input_inj (by rw [← hi x, ← hi y, h]))
  have st := starts_block M J L (le_trans (by gcongr) hs)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at st
  refine st.of_deg (D.deg_block w inlet outlet ?_) (by rwa [gather_block])
  intro m j l e
  obtain ⟨f, hf⟩ := sim m j l e
  exact ⟨f, fun x y => by rw [hf, hi, ho]; rfl⟩

end Cuts

/-! ## Unpacking a bundle

Relating the beginning obligation for a bundle to the one for
its slow clocks. -/

section

variable {L : ℕ} (p : Pace L) (d : Type) [Fintype d]

abbrev slowShape : Shape where
  W := Unit
  A := SlowMono p d
  B := SlowOps p d
  C := SlowMono p d

def slowTensor (x : (slowShape p d).Idx) : ℂ :=
  slow x.2.2.1 x.2.2.2 x.2.1

set_option backward.isDefEq.respectTransparency false in
theorem Bundle.unpack (b : Bundle) :
    Res (b.tensor p d) (tmul (slowTensor p d) (freight b.A b.A b.W)) := by
  refine res_pull Prod.snd id id id ?_
  intro y
  simp [tensor, tensorOver, tmul, split, freight, slowTensor]

theorem Bundle.gather_unpack (b : Bundle) :
    (b.shape p d).gather = ((slowShape p d).prod (freightShape b.A b.A b.W)).gather := by
  change _ = 20 * bits (Unit × b.W) +
    bits (SlowMono p d × b.A) + 20 * bits (SlowMono p d × b.A × b.W)
  rw [bits_prod Unit, Tensor.bits_subsingleton Unit, zero_add]
  rfl

theorem Bundle.starts (b : Bundle) (hb : b.Small p)
    {loss : ℝ} (h : Starts L (slowTensor p d) (p.light / 2) loss) :
    Starts L (b.tensor p d) p.light loss := by
  have hs : 0 ≤ p.light := by unfold Pace.light; positivity
  have hf : Fits (freightShape b.A b.A b.W) (p.light / 2) := by
    apply fits_freight
    have hw : 1 ≤ (Fintype.card b.W : ℝ) := by exact_mod_cast Fintype.card_pos (α := b.W)
    have ha : (Fintype.card b.A : ℝ) ≤ Real.exp (p.light / 100) :=
      le_trans (le_mul_of_one_le_right (by positivity) hw) hb
    rw [mul_assoc]
    calc
      _ ≤ (Real.exp (p.light / 100) * Real.exp (p.light / 100))^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity) (by positivity)) _
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
  have hs := h.prod (Starts.of_full (full_freight ..) (by positivity) hf)
  rw [add_halves, add_zero] at hs
  exact hs.of_deg (b.unpack p d).deg (by rw [gather_unpack])

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
