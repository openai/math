module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Sounding
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.TaylorShift

/-!
# The pivot from a failed estimate

Place a Taylor chip at each prime. In degree zero the weighted chip
row is exactly the statistic; normalize by the signed largest entry.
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

open scoped Classical

structure Crux (T : ℝ) where
  net : Finset (FinPlace ℚ)
  full : FullWindow x.μ T net
  i : Axis E
  j : Axis E
  exceeds : exp ((x.α-1/2+x.σ)*T) < |statistic x.t T net (x.φ T) i j|

variable {x} {T : ℝ}

namespace Crux

variable (c : x.Crux T)

def chip (q : FinPlace ℚ) (j : Fin x.P.k) :=
  if q ∈ c.net then chipAt (x.φ T) (log q.q - T) (x.d T) j else 0

def row (l : Slot E x.P.k) :=
  ∑ q ∈ c.net, weight q * c.chip q l.1 * actionRow c.i (x.t q) l.2

def anchor : Slot E x.P.k := (⟨0,x.P.k_pos⟩,c.j)

theorem anchor_eq : c.row c.anchor = statistic x.t T c.net (x.φ T) c.i c.j := by
  refine Finset.sum_congr rfl fun q h => ?_
  simp only [chip, ite_eq_left h, anchor, chipAt_zero]

lemma best : ∃ l, ∀ j, |c.row j| ≤ |c.row l| := by
  let : Nonempty (Slot E x.P.k) := ⟨c.anchor⟩
  exact Finite.exists_max (fun j => |c.row j|)

def slot := c.best.choose
def peak := c.row c.slot
def factor := c.peak⁻¹

theorem max (j) : |c.row j| ≤ |c.peak| := c.best.choose_spec j

theorem peak_high : exp ((x.α-1/2+x.σ)*T) < |c.peak| :=
  c.exceeds.trans_le (c.anchor_eq ▸ c.max c.anchor)

theorem positive : 0 < |c.peak| := (exp_pos _).trans c.peak_high

def pivot : Pivot (Slot E x.P.k) where
  i := c.slot
  w j := c.factor * c.row j
  bound j := by
    rw [factor, ← div_eq_inv_mul, abs_div, div_le_one c.positive]
    exact c.max j
  one := inv_mul_cancel₀ (abs_pos.mp c.positive)

def nib := x.nib T c.pivot c.i

def stake (y : ℝ) :=
  x.vol * x.φ T y * c.factor * x.u T / (x.walk T).steps

def offer : Offer x.P.k where
  net := c.net
  chip q j := c.factor * c.chip q j
  cut y := ⌊c.stake y⌋

theorem free (q) (h : q ∉ c.net) (j) : c.offer.chip q j = 0 := by
  simp [offer, chip, h]

theorem aim : c.offer.chipRow x.t c.i = c.pivot.w := by
  ext l
  simp only [Offer.chipRow, offer, pivot, row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

variable {I : Type} (s : Horizon I) (f : ∀ i, x.Crux (s.T i))

theorem factor_rate :
    s.Up (-x.α+1/2-20*x.P.β) (fun i => (f i).factor) := by
  refine (((s.exponential (x.α-1/2+x.σ)).inv.up.bound ?_).relax
    (by linarith only [x.P.spare]))
  exact Eventually.of_forall fun i =>
    (abs_inv _).le.trans (inv_anti₀ (exp_pos _) (f i).peak_high.le)

theorem desired_rate (z : I → ℝ) (hz : ∀ i, z i ∈ band x.P.η (s.T i)) (l : Axis E) :
    s.Up 0 (fun i => (f i).nib.desired (z i) l) := by
  unfold Nib.desired
  refine s.sum fun j => ?_
  have h : s.Up 0 (fun i => (f i).pivot.w (j,l)) :=
    (s.const 1).bound (Eventually.of_forall fun i => (f i).pivot.bound _)
  exact (h.mul ((x.W_rate hz).pow j.val)).relax (by rw [mul_zero, add_zero])

end Crux

variable (x)

theorem half_error_rate {I} (s : Horizon I) :
    s.Rate (-3*x.P.β) (fun i => (x.walk (s.T i)).error / 2) := by
  simpa only [sub_zero] using
    (x.error_rate s).div (s.pos_rate (a := 2) (by norm_num))

private structure Bias (T : ℝ) where
  c : x.Crux T
  z : ℝ
  low : z ∈ band x.P.η T
  f : ℝ
  good : |f - x.vol⁻¹| ≤ sharp x.P.η T

private theorem bias_small :
    ∀ᶠ T in atTop, ∀ b : x.Bias T, ∀ j,
      |(x.vol*b.f - 1) * b.c.nib.desired b.z j| ≤ (x.walk T).error / 2 := by
  apply Horizon.each
  intro I s b
  refine eventually_all.mpr fun j => ?_
  have u : s.Up (-1/2 + 2*x.P.η) (fun i => (b i).f - x.vol⁻¹) :=
    (x.sharp_rate s).up.bound (Eventually.of_forall fun i => (b i).good)
  have v := u.const_mul x.vol
  simp only [mul_sub, mul_inv_cancel₀ x.vol_pos.ne'] at v
  have d := Crux.desired_rate s (fun i => (b i).c) _ (fun i => (b i).low) j
  exact ((v.mul d).lt (x.half_error_rate s)
    (by linarith only [x.P.tiny,x.η_lt])).mono (fun _ => le_of_lt)

theorem bias :
    ∀ᶠ T in atTop, ∀ c : x.Crux T, ∀ z ∈ band x.P.η T, ∀ f,
      |f - x.vol⁻¹| ≤ sharp x.P.η T → ∀ j,
      |(x.vol*f - 1) * c.nib.desired z j| ≤ (x.walk T).error / 2 :=
  x.bias_small.mono fun _ h c z hz f hf => h ⟨c,z,hz,f,hf⟩

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
