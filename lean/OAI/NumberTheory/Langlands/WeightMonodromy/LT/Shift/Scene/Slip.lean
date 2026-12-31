module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Sounding

/-!
# Cheap motion along the short edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Scene

open ArithmeticGeometry.Langlands

variable (x : Scene E K)

structure Slip (T : ℝ) where
  w : ℝ
  high : w ∈ shore x.P.η T
  z : ℝ
  low : z ∈ band x.P.η T
  q : FinPlace ℚ
  close : |log q.q - w - z| ≤ exp (-(T^2))
  m : Word K (x.a T)

variable {x} {T : ℝ}

namespace Slip

variable (g : x.Slip T)

def left := Int.fract (exp g.w) + exp g.w * x.d T * x.W T g.z

def right := (g.q.q : ℝ) - ⌊exp g.w⌋

def err := g.w + g.z - log g.q.q

theorem error_bound : |g.err| ≤ exp (-(T^2)) := by
  rw [err, abs_sub_comm, ← sub_sub]
  exact g.close

theorem gap : g.left - g.right = g.q.q * (exp g.err - 1) := by
  have e : (g.q.q : ℝ) * exp g.err = exp g.w * exp g.z := by
    rw [err, exp_sub, exp_add, exp_log (place_pos _),
      mul_div_cancel₀ _ (place_pos _).ne']
  rw [left, Int.fract, right, mul_assoc, x.dW, mul_sub (g.q.q : ℝ), e]
  ring

def CheapBound :=
  CheapWord x.c (x.c.red (x.n T) (x.t g.q)) 0
    (((x.b T:ℝ) - x.a T) * log x.c.base)

def StreamBound :=
  ∀ l, |stream x.c x.P.k g.left g.m l - stream x.c x.P.k g.right g.m l| ≤ 1

variable {I : Type} (s : Horizon I) (f : ∀ i, x.Slip (s.T i))

theorem prime_rate : s.Rate x.P.η (fun i => (f i).q.q) := by
  have h := x.shore_pace s _ (fun i => (f i).high)
  refine ⟨Eventually.of_forall fun _ => place_pos _, s.slope_of_close h.tends 2 ?_⟩
  filter_upwards [x.band_small (s := s) (fun i => (f i).low)] with i hi
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp ((f i).close.trans (super_one _))
  constructor <;> linarith only [hi,a,b,(f i).low.1]

theorem cheap : ∀ᶠ i in s.F, (f i).CheapBound := by
  have h₁ := x.house_rate s (prime_rate s f)
  have h₂ : s.Rate (x.P.next - x.P.β)
      (fun i => exp (((x.b (s.T i):ℝ) - x.a (s.T i)) * log x.c.base)) := by
    apply s.rate_exp
    simp only [sub_mul, ← log_pow]
    exact (x.high_rate s).pace.sub (x.low_rate s).pace
  filter_upwards [h₁.le h₂ (by unfold Tune.next; linarith only [x.P.η_pos])] with i hi
  refine ⟨(x.c.int (x.t (f i).q) : K), ⟨_,rfl,rfl⟩, 1, x.t (f i).q, Nat.zero_lt_one,
    by simp, hi, ?_⟩
  simp

theorem left_rate : s.Up 0 (fun i => (f i).left) := by
  have a : s.Up 0 (fun i => Int.fract (exp (f i).w)) :=
    (s.const 1).bound_nn (Eventually.of_forall fun _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have b : s.Up 0 (fun i => exp (f i).w * x.d (s.T i)) :=
    (s.const 1).bound (Eventually.of_forall fun i => x.tiny (f i).high)
  exact a.add ((b.mul (x.W_rate (fun i => (f i).low))).relax (by norm_num))

theorem gap_rate : s.Up (-1) (fun i => (f i).left - (f i).right) := by
  have h : s.Up (-2) (fun i => (f i).err) :=
    (s.super _).bound (Eventually.of_forall fun i => (f i).error_bound)
  exact ((((prime_rate s f).up.mul (h.exp_sub (by norm_num))).relax
    (b := -1) (by linarith only [x.η_lt])).congr (Eventually.of_forall fun i => (f i).gap))

theorem stable : ∀ᶠ i in s.F, (f i).StreamBound := by
  have u := left_rate s f
  have e := gap_rate s f
  have v : s.Up 0 (fun i => (f i).right) := by
    simpa only [sub_sub_cancel] using u.sub (e.relax (by norm_num))
  unfold StreamBound stream ray
  simp only [← sub_mul]
  refine eventually_all.mpr fun l => ?_
  have h := (u.pow_sub v e l.1.val).mul (x.coords_rate s (fun i => (f i).m) l.2)
  exact (h.lt (s.pos_rate one_pos) (by linarith only [x.P.tiny])).mono (fun _ => le_of_lt)

end Slip

variable (x)

theorem shallow :
    ∀ᶠ T in atTop, ∀ p i, Shallow x.c x.t x.P.η T (x.a T) (x.b T) (x.n T) (x.N T)
      (x.nib T p i) := by
  have h : ∀ᶠ T in atTop, ∀ g : x.Slip T, g.CheapBound ∧ g.StreamBound := by
    apply Horizon.each
    exact fun s f => (Slip.cheap s f).and (Slip.stable s f)
  filter_upwards [x.space, h] with T sz h
  intro p i
  refine ⟨fun {z} => sz p z, fun hw => x.tiny hw, ?_⟩
  intro w z q hw hz hc
  exact ⟨(h ⟨w,hw,z,hz,q,hc,0⟩).1, fun m => (h ⟨w,hw,z,hz,q,hc,m⟩).2⟩

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
