module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Tune
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Rate

/-!
# Parameters of one putative smooth-rate violation

Bundle fixed parameters, not including the particular violation center T.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (E K) in
structure Scene where
  c : Codec E K
  R : Rows (AbsGal ℚ) K
  rank : Nonempty R.ι
  t : FinPlace ℚ → 𝓞 E
  α : ℝ
  σ : ℝ
  P : Tune (Fintype.card R.ι) (Module.finrank ℚ E) α σ
  C : ℝ
  pos : 0 < C
  bound (q) : house (t q : E) ≤ C * (q.q : ℝ) ^ α
  r : ℝ
  radius : 0 < r
  φ : ℝ → ℝ → ℝ
  profile : Profile r φ
  staff : Staff c R t P.k

namespace Scene

variable (x : Scene E K)

def a : ℝ → ℕ := layers x.c.base x.P.β
def b : ℝ → ℕ := layers x.c.base x.P.next
def n : ℝ → ℕ := layers x.c.base (x.α+12)
def N : ℝ → ℕ := capExp (x.P.β + x.P.δ)

def μ := x.r + 3
def u (T : ℝ) := exp ((x.α+5)*T)
def d (T : ℝ) := exp (-(1 + x.P.η*T + T ^ (0.7:ℝ)))

/-- Factor from length of far window. -/
def vol := 2 * (x.μ + 4)

def W (T s : ℝ) := (exp s - 1) / x.d T

theorem μ_pos : 0 < x.μ := add_pos x.radius (by norm_num)
theorem vol_pos : 0 < x.vol := mul_pos (by norm_num) (add_pos x.μ_pos (by norm_num))
theorem u_pos (T) : 0 < x.u T := exp_pos _
theorem d_pos (T) : 0 < x.d T := exp_pos _

theorem dW (T s) : x.d T * x.W T s = exp s - 1 :=
  mul_div_cancel₀ _ (x.d_pos T).ne'

theorem η_lt : x.P.η < 1/16 := by linarith only [x.P.short, x.P.tiny]

theorem next_pos : 0 < x.P.next := x.P.β_pos.trans x.P.gap
theorem long_pos : 0 < x.α + 12 := x.next_pos.trans x.P.next_lt

theorem modulus_pos (T) : 0 < x.N T := capExp_pos ..

theorem high {T} (h : 0 ≤ T) : x.b T ≤ x.n T :=
  layers_mono x.c.one_lt_base x.P.next_lt.le h

theorem low {T} (h : 0 ≤ T) : x.a T ≤ x.n T :=
  (layers_mono x.c.one_lt_base x.P.gap.le h).trans (x.high h)

def walk (T : ℝ) : Walk where
  steps := capExp 2 T
  M := capExp (3/2 + 5*x.P.β) T
  bins := capExp (3/2 + 3*x.P.β) T
  δ := exp ((-3/2 - 4*x.P.β)*T)
  τ := exp (-x.P.β*T)
  size := exp ((x.α + 6)*T)
  read := exp ((-3/2 - 10*x.P.β)*T)
  error := exp ((-3*x.P.β)*T)

theorem steps_pos (T) : 0 < (x.walk T).steps := capExp_pos ..

variable {I : Type} (s : Horizon I)

theorem steps_rate : s.Rate 2 (fun i => (x.walk (s.T i)).steps) :=
  s.cap_rate (by norm_num)

theorem M_rate : s.Rate (3/2 + 5*x.P.β) (fun i => (x.walk (s.T i)).M) :=
  s.cap_rate (by linarith only [x.P.β_pos])

theorem bins_rate : s.Rate (3/2 + 3*x.P.β) (fun i => (x.walk (s.T i)).bins) :=
  s.cap_rate (by linarith only [x.P.β_pos])

theorem δ_rate : s.Rate (-3/2 - 4*x.P.β) (fun i => (x.walk (s.T i)).δ) :=
  s.exponential _

theorem τ_rate : s.Rate (-x.P.β) (fun i => (x.walk (s.T i)).τ) :=
  s.exponential _

theorem size_rate : s.Rate (x.α + 6) (fun i => (x.walk (s.T i)).size) :=
  s.exponential _

theorem read_rate : s.Rate (-3/2 - 10*x.P.β) (fun i => (x.walk (s.T i)).read) :=
  s.exponential _

theorem error_rate : s.Rate (-3*x.P.β) (fun i => (x.walk (s.T i)).error) :=
  s.exponential _

theorem u_rate : s.Rate (x.α+5) (fun i => x.u (s.T i)) := s.exponential _

theorem d_rate : s.Rate (-x.P.η) (fun i => x.d (s.T i)) := by
  refine s.rate_exp ?_
  simp only [neg_div, add_div]
  simpa only [zero_add, add_zero] using
    (((s.small 1).add (s.slope x.P.η)).add
      (s.sublinear (a := 0.7) (by norm_num))).neg

theorem sharp_rate : s.Rate (-1/2 + 2*x.P.η) (fun i => sharp x.P.η (s.T i)) :=
  s.exponential _

theorem low_rate : s.Rate x.P.β (fun i => x.c.base ^ x.a (s.T i)) :=
  s.layers_rate x.c.one_lt_base x.P.β_pos.le

theorem high_rate : s.Rate x.P.next (fun i => x.c.base ^ x.b (s.T i)) :=
  s.layers_rate x.c.one_lt_base x.next_pos.le

theorem long_rate : s.Rate (x.α+12) (fun i => x.c.base ^ x.n (s.T i)) :=
  s.layers_rate x.c.one_lt_base x.long_pos.le

theorem modulus_rate : s.Rate (x.P.β + x.P.δ) (fun i => x.N (s.T i)) :=
  s.cap_rate (add_pos x.P.β_pos x.P.δ_pos).le

variable {s} {f : I → ℝ} (hf : ∀ i, f i ∈ band x.P.η (s.T i))

include hf

theorem band_rate : s.Up (-x.P.η) f :=
  (s.exponential _).up.bound_nn (Eventually.of_forall hf)

theorem band_small : ∀ᶠ i in s.F, f i ≤ 1 :=
  (x.band_rate hf).le (s.pos_rate one_pos) (neg_neg_of_pos x.P.η_pos)

theorem W_rate : s.Up 0 (fun i => x.W (s.T i) (f i)) := by
  simpa only [W, sub_self] using
    ((x.band_rate hf).exp_sub (neg_neg_of_pos x.P.η_pos)).div (x.d_rate s)

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
