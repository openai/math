/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

variable {g : Scale} {f : g.R → g.R}

/-- An interval admits legal parametrization by hyperreals. -/
theorem interval_legal {a b : g.R} (h : a ≤ b) :
    ∃ p : ℝˢ → g.R, Legal p ∧ (∀ x, a ≤ p x ∧ p x ≤ b) ∧
      ∀ y : g.R, a ≤ y → y ≤ b → p y.val = y := by
  let r (x : ℝˢ) := max a.val (min x b.val)
  have hm x : g.Mod (r x) := by rtrop +zetaDelta
  refine ⟨(fun x => g.res (r x)), g.legal_res_of_mod (by legal) hm, ?_, ?_⟩
  · intro x
    rtrop +zetaDelta [hm x]
  · intro y ya yb
    have e : r y.val = y.val := by rtrop +zetaDelta
    beta_reduce
    rw [e, Scale.res_val]


/-- A testable mesh, dense modulo all scales. -/
abbrev MeshIndex := HFin horizonN

instance : Nonempty MeshIndex := by
  have h := horizonN_gt 0
  unfold MeshIndex
  standardize with h
  exact ⟨⟨_,h⟩⟩

def meshWeight (i : MeshIndex) : ℝˢ := hval i / horizonH

theorem meshWeight_bounds (i : MeshIndex) :
    0 ≤ meshWeight i ∧ meshWeight i ≤ 1 := by
  unfold meshWeight horizonH
  standardize
  have h : (i.val : ℝ) < _ := Nat.cast_lt.mpr i.isLt
  exact ⟨by positivity, div_le_one_of_le₀ h.le (by positivity)⟩

theorem approx_meshWeight {x : ℝˢ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ i : MeshIndex, |meshWeight i - x| ≤ horizonH⁻¹ := by
  unfold MeshIndex meshWeight horizonH
  have h := horizonN_gt 0
  standardize with hx hx' h
  generalize capture = n at *
  rcases hx'.eq_or_lt with e|e
  · subst x
    cases n with
    | zero => exact (lt_irrefl _ h).elim
    | succ k =>
      refine ⟨⟨k,Nat.lt_succ_self k⟩,?_⟩
      simp only [Nat.cast_succ]
      rw [div_sub_one (by positivity : (k : ℝ)+1 ≠ 0)]
      simp [abs_div, abs_of_pos (show 0 < (k : ℝ)+1 by positivity)]
  · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h
    have z := Nat.floor_le (mul_nonneg hx hn.le)
    have t := Nat.lt_floor_add_one (x*n)
    have k : x*n < (n : ℝ) := by nlinarith

    refine ⟨⟨_,Nat.cast_lt.mp (z.trans_lt k)⟩,?_⟩
    dsimp
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn, inv_eq_one_div]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open Scale

def Scale.probeDial (g : Scale) (i : MeshIndex) : g.R :=
  g.res' (meshWeight i) (by rtrop only [meshWeight_bounds i])

@[legal] theorem Scale.legal_probeDial : Legal g.probeDial := by unfold probeDial meshWeight; legal

theorem Scale.probeDial_bounds (i : MeshIndex) : 0 ≤ g.probeDial i ∧ g.probeDial i ≤ 1 := by
  unfold probeDial res'
  rtrop only [meshWeight_bounds i]

theorem Scale.probeDial_surject {x : g.R} (hp : 0 ≤ x) (hq : x ≤ 1) : ∃ i, g.probeDial i = x := by
  obtain ⟨i,h⟩ := approx_meshWeight (x := x.val) (by rtrop) (by rtrop)
  exact ⟨i,res_eq (by rtrop [g.below])⟩

def Scale.probeMesh (a b : g.R) (i : MeshIndex) : g.R := a + g.probeDial i * (b-a)

@[legal] theorem Scale.legal_probeMesh : Legal (@Scale.probeMesh g) := by unfold Scale.probeMesh; legal

theorem Scale.probeMesh_bounds {a b : g.R} (h : a ≤ b) (i : MeshIndex) :
    a ≤ probeMesh a b i ∧ probeMesh a b i ≤ b := by
  obtain ⟨l,u⟩ := g.probeDial_bounds i
  unfold probeMesh
  constructor <;> nlinarith

theorem Scale.probeMesh_surject {a x b : g.R} (l : a ≤ x) (u : x ≤ b) :
    ∃ i, probeMesh a b i = x := by

  rcases (l.trans u).eq_or_lt with e|e
  · subst b
    exact ⟨Classical.ofNonempty,by simp [probeMesh]; exact le_antisymm l u⟩
  obtain ⟨i,h⟩ := probeDial_surject (x := (x-a)/(b-a))
    (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  exact ⟨i, by rw [probeMesh,h,div_mul_cancel₀ _ (sub_pos.mpr e).ne']; ring⟩

theorem Legal.max_interval (hf : Legal f) {a b : g.R} (h : a ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f x := by
  obtain ⟨i,t⟩ := Legal.exists_max (f := fun i => f (probeMesh a b i)) (by legal)
  refine ⟨_,(probeMesh_bounds h i).1,(probeMesh_bounds h i).2, fun y u v => ?_⟩
  obtain ⟨j,rfl⟩ := probeMesh_surject u v
  exact t j

/-- Small-tail threshold: if small at infinity and at an endpoint, small at
some finite point. -/
theorem Legal.cut (hf : Legal f) (h : ∀ x : g.R, 0 ≤ x → 1 ≺ x → f x ≺ 1)
    (e : ∃ b, 0 ≤ b ∧ f b ≤ 0) {r : g.R} (rp : 0 < r) (ra : 1 ≼ r) :
    ∃ x, 0 ≤ x ∧ x ≼ 1 ∧ f x ≤ r := by
  obtain ⟨b,bp,fb⟩ := e
  by_cases bl : b ≼ 1
  · exact ⟨_,bp,bl, fb.trans rp.le⟩
  by_contra! k
  let d := r / 2 / b
  have bn : b ≠ 0 := by trop
  have dp : 0 < d := by trop +zetaDelta
  have fee : d * b = r / 2 := div_mul_cancel₀ _ bn
  obtain ⟨x,xp,xb,m⟩ := Legal.max_interval (f:=fun x => min r (f x) + d*x)
    (by legal) bp
  have u := k 0 le_rfl (by trop)
  have ux := m 0 le_rfl bp
  rw [min_eq_left u.le, mul_zero, add_zero] at ux
  have dx := mul_le_mul_of_nonneg_left xb dp.le
  have xl : x ≼ 1 := by trop [h x xp]
  have v := k (x+1) (by trop) (by trop)
  have vx := m (x+1) (by trop) (by trop)
  rw [min_eq_left v.le, mul_add, mul_one] at vx
  trop

end OAI.NumberTheory.RankCircuits.NSA
