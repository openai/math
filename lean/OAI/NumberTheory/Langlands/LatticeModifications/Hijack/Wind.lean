module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Request
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Broadcast weather

A stencil direction can dilate the native speed by one factor per
summand. Through a neighborhood of colors we can expose any panel.
All inequalities at normalized stencil gauge 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates FieldSetup FieldSetup.Scope Real Filter _root_.Topology Pin
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}
variable {τ T : S.clock.Color} {V : S.clock.Panel → ℝ} {α ε δ : ℝ}

/-- Cool/full. -/
def chill (α : ℝ) := 1 - 10*α
/-- Test duration. -/
def hold (α : ℝ) := 1 + 4*α

def tempo (S : FieldSetup F) (τ : S.clock.Color) (V : S.clock.Panel → ℝ) (i : S.clock.Panel) :=
  V i / S.clock.speed τ i

def launch (S : FieldSetup F) (T : S.clock.Color) (j : ℝ) (i : S.clock.Panel) :=
  exp (T (S.clock.onset i) - j)

@[mk_iff] structure Wind (S : FieldSetup F) (τ : S.clock.Color) (V : S.clock.Panel → ℝ)
    (g ε α : ℝ) (i : S.clock.Panel) (T : S.clock.Color) (j δ : ℝ) : Prop where
  slot : 1+α < exp (stop S T i - T (S.clock.onset i))
  high : (1+α) * hold α * tempo S τ V i <
    launch S T j i * (V i + tempo S τ V i * g)
  chillable : chill α * ((1+α) * hold α) * tempo S τ V i *
    exp j * S.clock.speed T i < V i
  low : launch S T j i * (1+α) * (V i + δ) <
    (1-α) * hold α * tempo S τ V i
  saving : launch S T j i * (S.clock.speed τ i * (1-ε)) < 1

variable {g : ℝ}

lemma tempo_pos (i) (h : 0 < V i) : 0 < tempo S τ V i :=
  div_pos h (S.clock.speed_pos τ i)

lemma tempo_mul (S : FieldSetup F) (τ V i) :
    tempo S τ V i * S.clock.speed τ i = V i :=
  div_mul_cancel₀ _ (S.clock.speed_pos τ i).ne'

private lemma wind0 (ht : S.clock.Basic τ) (i) (hv : 0 < V i)
    (he : 0 < ε) (hg : 0 < g) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), Wind S τ V g ε α i τ 0 0 := by
  have ht' : 0 < tempo S τ V i := tempo_pos i hv
  have heq : launch S τ 0 i * S.clock.speed τ i = 1 := by
    simp [launch,ClockData.speed,ClockData.len]
  have eq : launch S τ 0 i * V i = tempo S τ V i :=
    (eq_div_iff (S.clock.speed_pos τ i).ne').mpr (by rw [mul_right_comm,heq,one_mul])
  have slot := one_lt_exp_iff.mpr (sub_pos.mpr (onset_lt_stop ht i))
  have high : ∀ᶠ α in 𝓝 (0:ℝ), (1+α) * hold α * tempo S τ V i <
      launch S τ 0 i * (V i + tempo S τ V i * g) := by
    refine gt_mem_nhds ?_ |> (show Continuous (fun a => (1+a)*hold a*tempo S τ V i)
      from by unfold hold; fun_prop).continuousAt
    simpa [hold,mul_add,eq] using mul_pos (show 0 < launch S τ 0 i from exp_pos _) (mul_pos ht' hg)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100),
    Ioo_mem_nhdsGT (sub_pos.mpr slot),high.filter_mono nhdsWithin_le_nhds]
    with α ha hslot hhi
  refine ⟨by linarith [hslot.2],hhi,?_,?_,?_⟩
  · rw [exp_zero,mul_one,mul_assoc,tempo_mul]
    refine mul_lt_of_lt_one_left hv ?_
    unfold chill hold
    nlinarith [ha.1,pow_pos ha.1 3]
  · rw [add_zero,mul_comm _ (1+α),mul_assoc,eq]
    refine mul_lt_mul_of_pos_right ?_ ht'
    unfold hold
    nlinarith [ha.1,ha.2]
  · rw [← mul_assoc,heq]
    linarith

private lemma wind_nhds (i) (h : Wind S τ V g ε α i τ 0 0) :
    ∀ᶠ z : S.clock.Color × ℝ × ℝ in 𝓝 (τ,0,0),
      Wind S τ V g ε α i z.1 z.2.1 z.2.2 := by
  have a := stop_continuous i
  have b := S.clock.continuous_speed
  have cmp {f g : S.clock.Color × ℝ × ℝ → ℝ} (hle : f (τ,0,0) < g (τ,0,0))
      (hf : Continuous f) (hg : Continuous g) :
      ∀ᶠ z in 𝓝 (τ,0,0), f z < g z :=
    hf.continuousAt.eventually_lt hg.continuousAt hle
  simp only [wind_iff,eventually_and]
  refine ⟨cmp h.slot ?_ ?_,cmp h.high ?_ ?_,cmp h.chillable ?_ ?_,cmp h.low ?_ ?_,
    cmp h.saving ?_ ?_⟩ <;> try unfold launch
  all_goals fun_prop

lemma windy (ht : S.clock.Basic τ) (hv : ∀ i, 0 < V i)
    (he : 0 < ε) (hg : 0 < g) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∃ δ ∈ Set.Ioo 0 ε,
      ∀ᶠ T in 𝓝 τ, ∀ j ∈ Set.Icc (-δ) δ, ∀ i,
        Wind S τ V g ε α i T j δ := by
  filter_upwards [eventually_all.mpr (fun i => wind0 ht i (hv i) he hg)] with α hw
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all.mpr (fun i => wind_nhds i (hw i)))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hd he)
  use δ, ⟨hδ,(lt_min_iff.mp hδ').2⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d,hd,fun T hT j hj => h (y := (T,j,δ)) ?_⟩
  have lt := (lt_min_iff.mp hδ').1
  have : |j| < d := ((abs_le.mpr hj).trans_lt lt)
  simp [Prod.dist_eq,hT,abs_of_pos hδ,this,lt]

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
