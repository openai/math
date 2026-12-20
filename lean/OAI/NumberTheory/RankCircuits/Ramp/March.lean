/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Bill
public import OAI.NumberTheory.RankCircuits.Polygon.Barrier

/-!
Two telescoping lemmas: displacement squares, and weighted tail bills.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth

variable {g : Scale} {A : Arena g} {V : A.Obj}

private theorem internal_slow {p : Scale} {n : ℕˢ}
    (small : p.Mod n) (f : fixed ℕ ⟶ᵢ ℝˢ)
    (slow : ∀ i < n, f (i+1) =ₐ[p.v] f i) :
    f n =ₐ[p.v] f 0 := by
  by_cases z : n = 0
  · subst n; trop
  obtain ⟨j,lt,w⟩ : ∃ j < n, ∀ i, i < n → |f (i+1)-f i| ≤ |f (j+1)-f j| := by
    standardize with z
    obtain ⟨j,h,b⟩ := Finset.exists_max_image (Finset.range n) (fun i => |f (i+1)-f i|)
      (by simpa using z)
    exact ⟨j,Finset.mem_range.mp h,fun i hi => b i (Finset.mem_range.mpr hi)⟩
  have h : |f n-f 0| ≤ n * |f (j+1)-f j| := by
    standardize with w
    rw [← Finset.sum_range_sub]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
      (fun _ hi => w _ (Finset.mem_range.mp hi))).trans ?_)
    simp
  trop [slow j lt]

theorem march_approx {n : ℕˢ} {p : Scale}
    {X : ℕˢ → g.R} (f : ℕˢ ⟶ᵢ ℝˢ)
    (small : p.Mod n) (le : p ≤ g)
    (l : Legal X) (z : (X 0).val =ₐ[p.v] f 0)
    (h : ∀ i < n, (X (i+1)).val - (X i).val =ₐ[p.v] f (i+1) - f i) :
    (X n).val =ₐ[p.v] f n := by
  obtain ⟨a,eq⟩ := l.approxNat (n:=n) (by trop [g.below])
  let q : ℕˢ ⟶ᵢ ℝˢ := ★(fun i => a i - f i)
  have k' (i) : q i = a i-f i := by standardize; rfl
  have h' : a n-f n =ₐ[p.v] a 0-f 0 := by
    rw [← k',← k']
    exact internal_slow small q fun i lt => by
      rw [k',k']; trop [eq i lt.le,eq (i+1) (by standardize with lt; omega),h i lt]
  trop [eq 0 (by standardize; omega),eq n le_rfl]

open Arena.Pt
variable {X : ℕˢ → V.Pt} {w : ℕˢ → g.R} {n : ℕˢ}

private def tail2 (x y : V.Pt) (z : g.R) :=
  max (x.tail y z) (y.tail x z)

private theorem tail2_triangle (x y z : V.Pt) (a b : g.R) :
    tail2 x z (a+b) ≤ tail2 x y a + tail2 y z b := by
  have h := z.tail_triangle y x b a
  rw [add_comm b a] at h
  unfold tail2; cash [x.tail_triangle y z a b]

theorem march_bill (sized : g.Mod n)
    (l : Legal X) (b : Legal w) (z : w 0 = 0) (p : 0 < w n)
    (step : ∀ i < n, 0 < w (i+1)-w i ∧
      Bill (X i) (X (i+1)) (w (i+1)-w i).val) :
    Bill (X 0) (X n) (w n).val := by
  intro a u h
  let d := a / w n
  let t (i) := tail2 (X 0) (X i) (-(d*w i))
  have tn : t n = tail2 (X 0) (X n) (-a) := by
    rw [show t n = tail2 (X 0) (X n) (-(d*w n)) from rfl,
      show d*w n = a from div_mul_cancel₀ a p.ne']
  have t0 : t 0 = 0 := by
    unfold t tail2; rw [z,mul_zero,neg_zero,max_self,tail_eq_zero,shift_zero]
  suffices (t n).val ≺ (w n).val by
    rw [tn] at this
    unfold tail2 at this
    rtrop
  by_contra fail
  let c := t n / (2*w n)
  have nn : 0 ≤ t n := (tail_nonneg ..).trans (le_max_left ..)
  have big : 1 ≼ c.val ∧ 0 < c := by unfold c; rtrop
  have depth : 0 ≤ d ∧ 1 ≺ d.val := by unfold d; rtrop
  have rise : c * w 0 - t 0 ≤ c * w n - t n := by
    refine Polygon.strict (f:=fun i => c*w i - t i) (by unfold t tail2; legal) sized ?_
    intro i lt
    let s := w (i+1) - w i
    obtain ⟨v,q⟩ : 0 < s ∧ Bill (X i) (X (i+1)) s.val := step i lt
    have q' : tail2 (X i) (X (i+1)) (-(d*s)) < c*s := by
      unfold tail2
      rtrop only [q (a:=d*s),big,v,depth]
    have add := tail2_triangle (X 0) (X i) (X (i+1)) (-(d*w i)) (-(d*s))
    rw [show -(d*w i) + -(d*s) = -(d*w (i+1)) by unfold s; ring] at add
    have add' : t (i+1) < t i + c*(w (i+1)-w i) := add.trans_lt (by gcongr)
    cash only [add']
  have cs : c*(2*w n) = t n := div_mul_cancel₀ _ (by cash)
  cash only [cs,big.2,p,rise,t0,z]

end OAI.NumberTheory.RankCircuits.Ramp
