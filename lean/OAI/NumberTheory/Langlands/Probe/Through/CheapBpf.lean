module

public import OAI.NumberTheory.Langlands.RankCube
public import OAI.NumberTheory.Langlands.Probe.Resolved

/-!
# Image propagation on a rectangle

Like the manuscript's propagation lemma, but measuring small image
via factorization through an object with small rank function `r`.
One cube step propagates this smallness by `Cube.Resolved.cheap`;
we iterate, no need for a sharp distance bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG


open Cube

namespace Through

variable {ι : Type}

/-- Number of steps used to cross a bounded interval with a given
backward allowance. -/
def steps (d : ℕ) (l u g : ℚ) : ℕ := ⌈d * (u-l) / g⌉₊ + 1

def cost (d : ι → ℕ) (l u : ι → ℚ) (g : ℚ) (S : Finset ι) :=
  ∏ i ∈ S, rCost (d i+1) ^ steps (d i) (l i) (u i) g

lemma cost_one (d : ι → ℕ) (l u : ι → ℚ) (g : ℚ) (S : Finset ι) :
    1 ≤ cost d l u g S :=
  Finset.one_le_prod₀ (fun _ _ => one_le_pow₀ (rCost_one_le _))

open Function

/-- Traverse one coordinate at a time, with a fixed number
of small rational steps in each. -/
private theorem traverse [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {l t u : ι → ℚ} {g : ℚ}
    (ht : ∀ i, l i ≤ t i) (hg : 0 < g)
    (P : (ι → ℚ) → ℝ → Prop) {a : ℝ} (ha : 0 ≤ a) (pt : P t a)
    (step : ∀ (x : ι → ℚ), t ≤ x → x ≤ u →
      ∀ (i : ι) (h : ℚ), 0 ≤ h → d i * h ≤ g → x i + h ≤ u i →
      ∀ b : ℝ, a ≤ b → P x b → P (update x i (x i + h)) (rCost (d i + 1) * b))
    (y : ι → ℚ) (ty : t ≤ y) (yu : y ≤ u) :
    P y (cost d l u g Finset.univ * a) := by
  let v (S : Finset ι) : ι → ℚ := fun j => if j ∈ S then y j else t j
  suffices ∀ S, P (v S) (cost d l u g S * a) by simpa [v] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa [v,cost]
  | @insert i S hi ih =>
    let n := steps (d i) (l i) (u i) g
    have hn : (0:ℚ) < n := by unfold n steps; positivity
    let h := (y i - t i) / n
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr (ty i)) hn.le
    have endp : t i + n*h = y i := by
      unfold h; rw [ mul_div_cancel₀ _ hn.ne']
      ring
    have dh : d i * h ≤ g := by
      unfold h
      rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm g, ← div_le_iff₀ hg]
      calc
        _ ≤ d i * (u i - l i) / g := by
          gcongr
          · exact yu i
          · exact ht i
        _ ≤ _ := (Nat.le_ceil _).trans (by unfold n steps; simp)
    let c := cost d l u g S * a
    have ca : a ≤ c := le_mul_of_one_le_left ha (cost_one ..)
    let x (k : ℕ) := update (v S) i (t i + k*h)
    have loop (k : ℕ) (hk : k ≤ n) :
        P (x k) (rCost (d i + 1) ^ k * c) := by
      induction k with
      | zero =>
        have vi : v S i = t i := ite_eq_right hi
        simpa [x, ← vi]
      | succ k ih =>
        have xi : x k i = t i + k*h := update_self ..
        have right : x k i + h ≤ u i := by
          rw [xi, add_assoc, ← add_one_mul, ← Nat.cast_succ]
          apply le_trans _ (yu i)
          rw [← endp]
          gcongr
        have nxt : x (k+1) = update (x k) i (x k i + h) := by
          simp [x, add_mul, add_assoc]
        rw [nxt, pow_succ', mul_assoc]
        refine step _ ?_ ?_ i h hh dh right _ (ca.trans
          (le_mul_of_one_le_left (ha.trans ca) (one_le_pow₀ (rCost_one_le _))))
          (ih (Nat.le_of_succ_le hk))
        · intro j
          by_cases e : j = i
          · rw [e, xi]
            exact le_add_of_nonneg_right (by positivity)
          · simp only [x, update_of_ne e, v]
            split
            · exact ty j
            · exact le_rfl
        · intro j
          by_cases e : j = i
          · rw [e]
            exact le_trans (le_add_of_nonneg_right hh) right
          · simp only [x, update_of_ne e, v]
            split
            · exact yu j
            · exact (ty j).trans (yu j)
    have xn : v (insert i S) = x n := by
      ext j
      by_cases e : j = i
      · simp [e, x,v,endp]
      · simp [x,v,e]
    rw [xn, cost, Finset.prod_insert hi, mul_assoc]
    exact loop n le_rfl

variable {T : DGCat.{0}} [Stable T] {d : ι → ℕ}
variable (P : Price T.triCat) (p : ℝ)
variable {X Y : (cat ℚ d T).Obj}

/-- Propagate small image from t across the rectangle [t,u].
Requires a low-rank bound in lower phases throughout the source rectangle
[z,u] slightly larger to the left (uniform step allowance g).
The constant depends only on d, g, u and a lower bound l on t. -/
theorem transfer [Fintype ι]
    {l z t u : ι → ℚ} {g : ℚ} (ht : l ≤ t)
    (hz : ∀ i, z i + g ≤ t i) (hg : 0 < g)
    (f : X ⟶ Y) {a : ℝ} (ha : 0 ≤ a)
    (low : ∀ w, z ≤ w → w ≤ u → ∀ k : ℕ,
      P.r (p - 1 - k) ((eval ℚ d T w).obj X) ≤ a)
    (base : P.RCheap p ((eval ℚ d T t).map f) a)
    (y : ι → ℚ) (ty : t ≤ y) (yu : y ≤ u) :
    P.RCheap p ((eval ℚ d T y).map f) (cost d l u g Finset.univ * a) := by
  classical
  refine traverse ht hg (fun w => P.RCheap p ((eval ℚ d T w).map f))
    ha base ?_ y ty yu
  intro x tx xu i h hh dh right b ab old
  let s := update x i (x i - d i * h)
  let K := koszul d s i hh ⋙ panel ℚ d T
  have res : Resolved (D := T.triCat) (K.flip.obj X) := resolved X _ _ hh
  let w (n : ℕ) := update x i (x i - d i * h + n*h)
  have val (v) : K.obj v = eval ℚ d T (w (level v)) := by
    change (panel ..).obj ((koszul ..).obj _) = _
    rw [koszul_obj, panel_obj, Koszul.level_eq]
    congr 1
    ext j
    by_cases e : j = i
    · simp [e, s, w]
    · simp [s,w,e]
  let v : Vtx (d i + 1) := fun _ => true
  have vh : level v = d i + 1 := by simp [level,v]
  have fin : w (d i + 1) = update x i (x i + h) := by
    simp [w, add_mul, ← add_assoc]
  rw [← fin, ← vh, ← val, vh]
  refine res.cheap P p v vh (K.flip.map f) b (ha.trans ab) ?_ ?_
  · intro j k
    change P.r _ ((K.obj j).obj X) ≤ _
    rw [val]
    refine (low _ ?_ ?_ k).trans ab
    · intro m
      by_cases e : m = i
      · simp only [e, w, update_self]
        have : 0 ≤ level j * h := by positivity
        linarith [tx i, hz i]
      · simpa [w,e] using (show z m ≤ x m by linarith [tx m, hz m])
    · intro m
      by_cases e : m = i
      · simp only [e,w,update_self]
        have le : level j ≤ d i + 1 := by
          have := level_add_codim j
          omega
        have bound : level j * h ≤ (↑(d i + 1) : ℚ) * h := by gcongr
        push_cast at bound
        linarith only [right,bound]
      · simpa [w,e] using xu m
  · intro j hj
    change P.RCheap p ((K.obj j).map f) b
    rw [val,hj,show w (d i) = x by simp [w]]
    exact old

end Through
end OAI.NumberTheory.Langlands.Probe
