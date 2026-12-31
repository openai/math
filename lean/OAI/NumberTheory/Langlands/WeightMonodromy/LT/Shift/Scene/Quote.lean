module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene.Crux

/-!
# Far-edge Taylor evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Scene

variable (x : Scene E K)

theorem chip_bounds :
    ∀ᶠ T in atTop, ChipBounds (x.φ T) (exp (x.P.β*T)) x.P.k := by
  filter_upwards [x.profile.1, eventually_all.mpr (fun j : Fin (x.P.k+1) =>
    x.profile.2 j x.P.β x.P.β_pos)] with T a b
  exact ⟨a.1, fun i h => b ⟨i,Nat.lt_succ_of_le h⟩⟩

structure Quote (T : ℝ) where
  c : x.Crux T
  z : ℝ
  y : ℝ
  q : FinPlace ℚ
  drift : Drift x.P.η x.μ T z y q

variable {x} {T : ℝ}

namespace Quote

variable (p : x.Quote T)

def height := log p.q.q - T
def mid := x.φ T (p.height - p.z)
def ask := x.φ T p.y
def say := ∑ j, p.c.chip p.q j * (x.W T p.z)^j.val

theorem low : p.z ∈ band x.P.η T := p.drift.x
theorem close : |p.height - p.z - p.y| ≤ exp (-(T^2)) := p.drift.link

private theorem height_bound (h : p.z ≤ 1) : |p.height| ≤ x.μ + 7 := by
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp p.drift.bound
  obtain ⟨u,v⟩ := abs_le.mp (p.close.trans (super_one _))
  constructor <;> linarith only [p.low.1,h,a,b,u,v]

private theorem outside (hq : p.q ∉ p.c.net)
    (hs : Function.support (x.φ T) ⊆ Set.Icc (-x.r) x.r) (h : p.z ≤ 1) :
    p.mid - p.say = 0 := by
  have zero : p.mid = 0 := by
    by_contra hn
    obtain ⟨a,b⟩ := hs (show p.height - p.z ∈ Function.support (x.φ T) from hn)
    refine hq ((p.c.full _).2 ?_)
    change |p.height| ≤ x.r + 3
    rw [abs_le]
    constructor <;> linarith only [p.low.1,h,a,b]
  simp [zero, say, Crux.chip, hq]

theorem stack :
    p.c.offer.stack p.q (p.c.nib.W p.z) = p.c.factor * p.say := by
  unfold Offer.stack say
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

variable {I : Type} (s : Horizon I) (f : ∀ i, x.Quote (s.T i))

private theorem near : ∀ᶠ i in s.F, (f i).z ≤ 1 :=
  x.band_small (fun i => (f i).low)

private theorem prime : s.Rate 1 (fun i => (f i).q.q) := by
  refine ⟨Eventually.of_forall fun _ => place_pos _,
    s.slope_of_close (s.slope 1) (x.μ+7) ?_⟩
  filter_upwards [near s f] with i hi
  rw [one_mul]
  exact (f i).height_bound hi

theorem house_up : s.Up x.α (fun i => house (x.t (f i).q : E)) := by
  simpa only [mul_one] using x.house_rate s (prime s f)

theorem ask_up : s.Up x.P.β (fun i => (f i).ask) :=
  (s.exponential _).up.bound
    ((s.tends.eventually x.chip_bounds).mono fun _ h => h.val _)

private theorem lip : s.Up (-1) (fun i => (f i).ask - (f i).mid) := by
  refine (((s.exponential x.P.β).up.mul (s.super (-2))).relax (b := -1)
    (by linarith only [x.P.tiny])).bound ?_
  filter_upwards [s.tends.eventually x.chip_bounds] with i hi
  rw [abs_sub_comm]
  exact (hi.lip x.P.k_pos _ _).trans
    (mul_le_mul_of_nonneg_left (f i).close (exp_pos _).le)

private theorem tail : s.Up (-1) (fun i => (f i).mid - (f i).say) := by
  obtain ⟨A,hA,est⟩ := ChipBounds.estimate x.P.k x.P.k_pos
  have z : s.Up (-x.P.η) (fun i => (f i).z) := x.band_rate (fun i => (f i).low)
  have h := ((s.exponential x.P.β).up.const_mul A).mul (z.pow x.P.k)
  refine (h.relax (b := -1) (by linarith only [x.P.long,x.P.tiny])).bound ?_
  filter_upwards [s.tends.eventually x.chip_bounds, s.tends.eventually x.profile.1,
    near s f] with i hb hs hz
  have pos := (f i).low.1
  by_cases hq : (f i).q ∈ (f i).c.net
  · simp only [say, Crux.chip, ite_eq_left hq]
    exact est hb (x.dW _ _) ⟨pos,hz⟩
  · rw [(f i).outside hq hs.2 hz, abs_zero]
    positivity

theorem mismatch : s.Up (-1) (fun i => (f i).ask - (f i).say) := by
  simpa only [sub_add_sub_cancel] using (lip s f).add (tail s f)

end Quote

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
