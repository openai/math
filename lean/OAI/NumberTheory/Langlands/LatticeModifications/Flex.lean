module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial

public import OAI.NumberTheory.Langlands.LatticeModifications.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fast
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Reading duration budget at each leaf of a chime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology Real
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}

namespace FieldSetup

/-- An observation interval long enough for fee `g`;
depth bill `R * v k` on each panel. -/
def Spring (S : FieldSetup F) (t : S.clock.Color) (x : Chip) (m : Micro) (j : m.Leaf)
    (h g R : ℝ) (v : S.clock.Panel → ℝ) :=
  ∃ T > 0, h/T ≤ g + (m.lg^2)⁻¹ ∧
    ∀ (b : S.chassis.Row m j) k,
      x.leafAmp m j * m.M^2 * T * exp (S.chassis.shift m j b) *
        S.clock.speed (S.dial t (S.chassis.variant m j b)).color k ≤ R * v k

variable {h R a : ℝ}

/-- Scanner test. -/
lemma spring_none {t} {x : Chip} {m} {g} {v : S.clock.Panel → ℝ} {T}
    (ht : 0 < T) (hg : h/T ≤ g)
    (hpay : ∀ k, x.speed m * T * S.clock.speed t k ≤ R * v k) :
    S.Spring t x m none h g R v := by
  refine ⟨T,ht,hg.trans (le_add_of_nonneg_right (by positivity)),fun b k => ?_⟩
  rw [Chip.leafAmp, mul_comm (x.amp m), Chassis.shift, exp_zero, mul_one]
  exact hpay k

private lemma labor {m : I → Micro} (hm : BigMicro U m) (x : Chip)
    (hh : 0 < h) {C F : ℝ} (hc : 0 < C) (hf : 0 < F) :
    ∀ᶠ i in U.f,
      (m i).workerAmp * (m i).M^2 * (h * (m i).lg^2) * exp (m i).trunc * C ≤ x.speed (m i) * F := by
  growth unfold [Micro.workerAmp,Micro.trunc] [hm.scale,hm.speed x,hh,hc,hf]

lemma spring_workers {m : I → Micro} (hm : BigMicro U m)
    {t : I → S.clock.Color} {t₀} (ht : Tendsto t U.f (𝓝 t₀))
    (x : Chip) (hh : 0 < h) (hR : 0 < R) (ha : 0 < a) :
    ∀ᶠ i in U.f, ∀ F, x.speed (m i) ≤ F → ∀ j,
      S.Spring (t i) x (m i) (some j) h 0 (R*F) (fun _ => a) := by
  have hpay v k : ∀ᶠ i in U.f,
      (m i).workerAmp * (m i).M^2 * (h * (m i).lg^2) * exp (m i).trunc *
        S.clock.speed (S.dial (t i) v).color k ≤ x.speed (m i) * (R * a) := by
    obtain ⟨C,hc⟩ :=
      ((((continuous_apply k).comp (S.clock.continuous_speed.comp
        (S.continuous_color v))).tendsto t₀).comp ht).isBoundedUnder_le
    filter_upwards [hc,labor hm x hh (show 0 < max C 1 from by positivity) (mul_pos hR ha)]
      with i hc hcost
    exact (mul_le_mul_of_nonneg_left (hc.trans (le_max_left ..)) (by positivity)).trans hcost

  filter_upwards [eventually_all.mpr (fun v => eventually_all.mpr (hpay v))]
    with i hpay F hF j
  refine ⟨_,show 0 < h * (m i).lg^2 by positivity, ?_, ?_⟩
  · rw [zero_add]; field_simp; exact le_rfl
  · intro b k
    have he := ((m i).recut_bounds (S.chassis.shift_mem (m i) (some j) b)).2.le
    rw [Chip.leafAmp,mul_comm R F, mul_assoc F]
    refine le_trans ?_ ((hpay (S.chassis.variant _ _ b) k).trans
      (mul_le_mul_of_nonneg_right hF (mul_pos hR ha).le))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))
      (S.clock.speed_pos ..).le

end FieldSetup

namespace Station

variable {b f : Badge} {k : ℕ} {h g a R δ : ℝ}

lemma Valid.spring_workers (hv : r.Valid U A) (hf : r.Fast U A k f)
    (hb : b ∈ A.atSlot k) (hh : 0 < h) (hr : 0 < R) (ha : 0 < a)
    {t : I → S.clock.Color} {t₀} (ht : Tendsto t U.f (𝓝 t₀)) :
    ∀ᶠ i in U.f, ∀ j,
      S.Spring (t i) (r.x b) (r.micro i b) (some j) h 0 (R*r.sprint f i) (fun _ => a) := by
  have hm := hv.flight.big b (Badges.mem_atSlot.mp hb).1
  have hF : ∀ᶠ i in U.f, r.sprint b i ≤ r.sprint f i := by
    by_cases h : b = f
    · simp [h]
    exact ((hf.2 _ hb h).eventually_speed_lt
      (hv.flight.big f (Badges.mem_atSlot.mp hf.1).1) hm).mono (fun _ => le_of_lt)

  filter_upwards [hF,FieldSetup.spring_workers hm ht (r.x b) hh hr ha] with i hi h'
  exact h' _ hi

lemma Valid.spring_fast (hv : r.Valid U A) (hb : b ∈ A)
    (hh : 0 < h) (hg : 0 < g) (hgap : h < R*g) (hd : 0 < δ) :
    ∀ᶠ i in U.f,
      S.Spring ((r.s i).color b.col) (r.x b) (r.micro i b) none h (g+δ) (R*r.sprint b i)
        (r.range b) := by
  have hpay k : ∀ᶠ i in U.f,
      h/g * S.clock.speed ((r.s i).color b.col) k ≤ R * r.range b k :=
    ((((continuous_apply k).comp S.clock.continuous_speed).tendsto _).comp
      (hv.s.color _ hb) |>.const_mul (h/g)).eventually <|
        ge_mem_nhds (mul_lt_mul_of_pos_right ((div_lt_iff₀ hg).mpr hgap) (r.range_pos b k))
  filter_upwards [eventually_all.mpr hpay] with i hi
  refine FieldSetup.spring_none (div_pos hh hg) ?_ ?_
  · rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hh.ne']
    exact le_add_of_nonneg_right hd.le
  · intro k
    rw [mul_assoc,mul_comm R,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi k) (by positivity)

lemma Valid.spring_slow (hv : r.Valid U A) (hf : r.Fast U A k f)
    (hb : b ∈ A.atSlot k) (hbf : b ≠ f)
    (hh : 0 < h) (hr : 0 < R) (ha : 0 < a) (hd : 0 < δ) :
    ∀ᶠ i in U.f,
      S.Spring ((r.s i).color b.col) (r.x b) (r.micro i b) none h δ
        (R*r.sprint f i) (fun _ => a) := by
  have hb' := (Badges.mem_atSlot.mp hb).1
  have hrat : Tendsto (fun i => r.sprint b i / r.sprint f i) U.f (𝓝 0) :=
    (hf.2 _ hb hbf).speed
      (hv.flight.big f (Badges.mem_atSlot.mp hf.1).1) (hv.flight.big b hb')
  have hpay k : ∀ᶠ i in U.f,
      r.sprint b i / r.sprint f i * (h/δ) * S.clock.speed ((r.s i).color b.col) k ≤ R * a :=
    ((hrat.mul_const (h/δ)).mul ((((continuous_apply k).comp S.clock.continuous_speed).tendsto _).comp
      (hv.s.color _ hb'))).eventually <| ge_mem_nhds (by simpa using mul_pos hr ha)
  filter_upwards [eventually_all.mpr hpay] with i hi
  refine FieldSetup.spring_none (div_pos hh hd) ?_ ?_
  · field_simp; exact le_rfl
  · intro k
    rw [mul_assoc R, mul_comm (r.sprint f i), ← mul_assoc R,
      ← div_le_iff₀ (r.sprint_pos ..),mul_div_right_comm,mul_div_right_comm]
    exact hi k

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
