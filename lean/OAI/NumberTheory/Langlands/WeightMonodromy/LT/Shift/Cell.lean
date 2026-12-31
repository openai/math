module

public import OAI.SetTheory.Langlands.Few
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Integer-coordinate cubes and the pivot

Real slots indexed by a fixed finite set, stored rounded mod M.
One slot is replaced by a bounded linear combination with
coefficient one on itself (a determinant-one trick, encoding
the detected signal direction).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open SetTheory.Langlands

open Real

variable {X : Type}

/-- An absolute integer bound entails a count. -/
def count (r : ℝ) := (Finset.Icc (-⌈r⌉) ⌈r⌉).card

lemma few_count {r} {f : X → ℤ} (h : ∀ x, |(f x:ℝ)| ≤ r) : Few (count r) f := by
  refine Few.of_subset (S:= ↑(Finset.Icc (-⌈r⌉) ⌈r⌉)) (fun x => Finset.mem_Icc.mpr (abs_le.mp ?_)) ?_
  · exact_mod_cast (h x).trans (Int.le_ceil r)
  · exact (Set.encard_coe_eq_coe_finsetCard _).le

lemma fl (x : ℝ) : |⌊x⌋-x| ≤ (1:ℝ) :=
  abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

lemma few_floor : FewAdd (count 3) (fun x : ℝ => ⌊x⌋) := by
  apply few_count
  rintro ⟨x, y⟩
  dsimp; push_cast
  rw [abs_le]; constructor <;> linarith [abs_le.mp (fl x), abs_le.mp (fl y), abs_le.mp (fl (x+y))]

variable {N : ℕ}

lemma few_center [NeZero N] :
    FewAdd (count 2) (fun x : ZMod N => (x.valMinAbs : ℝ)) := by
  have d (x y : ZMod N) :
      (N:ℤ) ∣ (x+y).valMinAbs - x.valMinAbs - y.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.coe_valMinAbs]
  choose q hq using d
  refine ((few_count (f := Function.uncurry q) (r := 2) ?_).map (fun z => (N:ℝ)*z)).congr ?_
  · rintro ⟨x, y⟩; dsimp
    suffices |q x y| ≤ 2 by exact_mod_cast this
    have pos : 0 < (N:ℤ) := by exact_mod_cast NeZero.pos N
    rw [abs_le]; constructor <;>
      apply le_of_mul_le_mul_left _ pos <;> rw [← hq] <;>
      linarith [x.valMinAbs_mem_Ioc.1, x.valMinAbs_mem_Ioc.2,
        y.valMinAbs_mem_Ioc.1, y.valMinAbs_mem_Ioc.2,
        (x+y).valMinAbs_mem_Ioc.1, (x+y).valMinAbs_mem_Ioc.2]
  · rintro ⟨x, y⟩; dsimp; exact_mod_cast (hq x y).symm

abbrev Cell (ι : Type) (N : ℕ) := ι → ZMod N

variable {ι : Type}

def snap (x : ι → ℝ) (j : ι) : ℤ := ⌊x j⌋

def store (N) (x : ι → ℝ) : Cell ι N := fun j => (snap x j : ZMod N)

def center (z : Cell ι N) (j : ι) : ℝ := (z j).valMinAbs

variable [Fintype ι]

lemma few_snap : FewAdd (count 3 ^ Fintype.card ι) (@snap ι) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact FewAdd.pi fun i => few_floor.precomp (Pi.evalAddMonoidHom _ i)

lemma few_cell [NeZero N] : FewAdd (count 2 ^ Fintype.card ι) (center (ι:=ι) (N := N)) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact FewAdd.pi fun i => few_center.precomp (Pi.evalAddMonoidHom _ i)

lemma norm_center_store [NeZero N] (x : ι → ℝ) (h : 2*(‖x‖+1)<N) :
    ‖center (store N x)-x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have t : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have e : (store N x i).valMinAbs = ⌊x i⌋ := by
    refine (ZMod.valMinAbs_spec ..).mpr ⟨rfl, ?_, ?_⟩
    · exact_mod_cast (by linarith [abs_le.mp (fl (x i)), abs_le.mp t] :
        - (N:ℝ) < ⌊x i⌋ * 2)
    · exact_mod_cast (by linarith [abs_le.mp (fl (x i)), abs_le.mp t] :
        (⌊x i⌋:ℝ) * 2 ≤ (N:ℝ))
  rw [Pi.sub_apply, center, e]
  exact fl _

structure Pivot (ι : Type) where
  i : ι
  w : ι → ℝ
  bound (j) : |w j| ≤ 1
  one : w i = 1

namespace Pivot

variable [DecidableEq ι] (p : Pivot ι)

def write (x : ι → ℝ) := Function.update x p.i (p.w ⬝ᵥ x)

def read : (ι → ℝ) →+ (ι → ℝ) where
  toFun x := Function.update x p.i (2*x p.i - p.w ⬝ᵥ x)
  map_zero' := by simp
  map_add' x y := by
    funext j
    by_cases h : j = p.i <;> simp [h, dotProduct_add]
    ring

theorem read_write (x) : p.read (p.write x) = x := by
  have t : p.write x = x + Pi.single p.i (p.w ⬝ᵥ x - x p.i) := by
    funext j
    by_cases h : j = p.i <;> simp [write, h]
  funext j
  by_cases h : j = p.i
  · rw [t, h]
    simp [read, dotProduct_add, p.one]; ring
  · simp [read, write, h]

omit [DecidableEq ι] in
private lemma dot_bound (x : ι → ℝ) :
    |p.w ⬝ᵥ x| ≤ Fintype.card ι * ‖x‖ := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  convert (Finset.sum_le_sum fun j _ =>
    show |p.w j * x j| ≤ 1 * ‖x‖ by
      rw [abs_mul]
      exact mul_le_mul (p.bound _) (norm_le_pi_norm x j) (abs_nonneg _) zero_le_one) using 1
  simp

theorem norm_write (x : ι → ℝ) :
    ‖p.write x‖ ≤ (1+Fintype.card ι)*‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), add_mul, one_mul]
  intro j
  by_cases h : j = p.i <;> simp [write, h]
  · exact (p.dot_bound x).trans (by simp)
  · exact (norm_le_pi_norm x j).trans (le_add_of_nonneg_right (by positivity))

private lemma read_one (x : ι → ℝ) (hx : ‖x‖ ≤ 1) :
    ‖p.read x‖ ≤ 2 + Fintype.card ι := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have t (j) : |x j| ≤ 1 := (norm_le_pi_norm x j).trans hx
  intro j
  by_cases h : j = p.i <;> simp [read, h]
  · refine (abs_sub ..).trans (add_le_add ?_ ((p.dot_bound _).trans
      (mul_le_of_le_one_right (by positivity) hx)))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by norm_num) (t _)
  · exact (t _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)])

variable (f : (ι → ℝ) →+ (ι → ℝ))

def unpack (z : Cell ι N) := snap (f (p.read (center z)))

def upFee (ι : Type) [Fintype ι] : ℕ :=
  let m := count 3 ^ Fintype.card ι
  count 2 ^ Fintype.card ι * m * m

theorem few_unpack [NeZero N] : FewAdd (upFee ι) (p.unpack (N := N) f) :=
  few_snap.comp ((few_cell (N := N)).postcomp (f.comp p.read))

def overFee (ι : Type) [Fintype ι] (C : ℝ) : ℕ :=
  count (2+C*(2+Fintype.card ι)) ^ Fintype.card ι

theorem few_unpack_store [NeZero N] (x : X → ι → ℝ) (t : X → ι → ℤ)
    (hx : ∀ m, 2*(‖p.write (x m)‖+1)<N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, ‖f y‖ ≤ C*‖y‖)
    (ht : ∀ m j, |f (x m) j - t m j| ≤ 1) :
    Few (overFee ι C) (fun m => p.unpack f (store N (p.write (x m))) - t m) := by
  rw [overFee, ← Finset.card_univ, ← Finset.prod_const]
  refine Few.pi fun j => few_count fun m => ?_
  let v := center (store N (p.write (x m)))
  have b := p.read_one (v - p.write (x m)) (norm_center_store _ (hx m))
  rw [map_sub, p.read_write] at b
  have g := (hf _).trans (mul_le_mul_of_nonneg_left b hC)
  rw [map_sub] at g
  have gj := (norm_le_pi_norm _ j).trans g
  rw [Pi.sub_apply, Real.norm_eq_abs] at gj
  rw [Pi.sub_apply, Int.cast_sub, Finset.card_univ]
  change |(⌊f (p.read v) j⌋:ℝ)-t m j| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp gj, abs_le.mp (ht m j), abs_le.mp (fl (f (p.read v) j))]

end Pivot
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
