module

public import OAI.Optimization.Langlands.Thermal.Fresh
public import OAI.Optimization.Langlands.Thermal.Mist

/-!
# First response to a small probe perturbation
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

def air (c : ℝ) (n : ℕ) := c * δ n

theorem lim_air (c) : Tendsto (air c) sky (𝓝 0) := by
  unfold air
  simpa using limδ.const_mul c

theorem air_pos {c} (hc : 0 < c) (n) : 0 < air c n := mul_pos hc (δpos _)

theorem scale_constant {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {s : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    (Score.constant k : Score L).scale s = Score.constant (s*k) := by
  let g := (0 : Score L).grid
  exact ((g.realizes_constant k).scale hs).eq_of (g.realizes_constant _) (fun _ => rfl)

namespace Fresh

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

def blow (c : ℝ) (l : C.Leg) (T : Score P.L) (n : ℕ) : Score (B.L n) :=
  (H.e n).tensor ((A.F n).X l) (T.scale (air c n))

def rate (c : ℝ) (l : C.Leg) (T : Score P.L) (n) (x : B.L n) : ℝ :=
  (mass (C.a l) (H.blow c l T n) x - (B.F n).μ l x) / (C.a l * air c n)

def draft (c : ℝ) (l : C.Leg) (T : Score P.L) (x : B.Seq) : ℝ :=
  limUnder sky fun n => H.rate c l T n (x n)

def wind (c : ℝ) (l : C.Leg) (T : Score P.L) : B.Cut → ℝ := B.read fun x => H.draft c l T x.val

variable {c : ℝ} {T U : Score P.L}

theorem blow_bounded (h : T.Bounded) (c l n) : (H.blow c l T n).Bounded :=
  ((A.F n).bounded _).tensor _ (h.scale _)

theorem blow_mono (h : T ≤ U) (c l n) : H.blow c l T n ≤ H.blow c l U n :=
  (H.e n).tensor_mono le_rfl (Score.scale_mono h _)

theorem blow_constant (hc : 0 < c) (l k n) :
    H.blow c l (.constant k) n = ((B.F n).X l).addConst (air c n * k) := by
  rw [blow, scale_constant (air_pos hc n).le, H.legs, IndepPair.tensor_zero,
    IndepPair.tensor_constant_right]

theorem rate_as_pair (c l T n x) :
    H.rate c l T n x =
      ((dye (C.a l) (H.blow c l T n)).pair (Score.ind x) -
        (dye (C.a l) ((B.F n).X l)).pair (Score.ind x)) / air c n := by
  rw [rate, Legs.μ, mass, mass, ← mul_sub, mul_div_mul_left _ _ (C.a_ne l)]

@[simp] theorem rate_bot (c l T n) : H.rate c l T n ⊥ = 0 := by simp [rate]

theorem rate_inc (hc : 0 < c) (l) (h : T.Bounded) (j : U.Bounded) (e : T ≤ U)
    (n) {x y} (g : x ≤ y) :
    H.rate c l T n y - H.rate c l T n x ≤ H.rate c l U n y - H.rate c l U n x := by
  have t := cutpair_inc (dye_bounded (H.blow_bounded h c l n) (C.a l))
    (dye_bounded (H.blow_bounded j ..) _) (dye_mono _ (H.blow_mono e c l n)) g
  simp only [rate_as_pair, ← sub_div]
  exact div_le_div_of_nonneg_right (by linear_combination t) (air_pos hc n).le

theorem rate_mono (hc : 0 < c) (l) (h : T.Bounded) (j : U.Bounded) (e : T ≤ U) (n x) :
    H.rate c l T n x ≤ H.rate c l U n x := by
  simpa using H.rate_inc hc l h j e n (bot_le (a := x))

theorem lim_rate_flat (hc : 0 < c) (l k x) :
    Tendsto (fun n => H.rate c l (.constant k) n (x n)) sky (𝓝 (k * B.massLim l x)) := by
  have t := (lim_air c).const_mul (C.a l)
  rw [mul_zero] at t
  have d := lim_exp_sub t (fun n => mul_ne_zero (C.a_ne _) (air_pos hc n).ne')
    (tendsto_const_nhds (x := k))
  refine (d.mul (B.lim_mass l x)).congr fun n => ?_
  rw [rate, Legs.μ, H.blow_constant hc, mass_shift (C.a_ne _), mul_assoc]
  ring

theorem lim_rate (hc : 0 < c) (l) (h : T.Bounded) (x) :
    Tendsto (fun n => H.rate c l T n (x n)) sky (𝓝 (H.draft c l T x)) := by
  obtain ⟨a, b, lo, hi⟩ := h
  have h : T.Bounded := ⟨a, b, lo, hi⟩
  have da := (H.lim_rate_flat hc l a x).eventually (le_mem_nhds (sub_one_lt _))
  have db := (H.lim_rate_flat hc l b x).eventually (ge_mem_nhds (lt_add_one _))
  apply sky_compact isCompact_Icc
  filter_upwards [da, db] with n d e
  exact ⟨le_trans d (H.rate_mono hc l (Score.bounded_constant a) h lo n _),
    le_trans (H.rate_mono hc l h (Score.bounded_constant b) hi n _) e⟩

theorem draft_constant (hc : 0 < c) (l k x) :
    H.draft c l (.constant k) x = k * B.massLim l x :=
  (H.lim_rate_flat hc l k x).limUnder_eq

theorem draft_inc (hc : 0 < c) (l) (h : T.Bounded) (j : U.Bounded) (e : T ≤ U)
    {x y} (g : x ≤ y) :
    H.draft c l T y - H.draft c l T x ≤ H.draft c l U y - H.draft c l U x :=
  le_of_tendsto_of_tendsto'
    ((H.lim_rate hc l h y).sub (H.lim_rate hc l h x))
    ((H.lim_rate hc l j y).sub (H.lim_rate hc l j x)) (fun n => H.rate_inc hc l h j e n (g n))

theorem wind_cls (hc : 0 < c) (l) (h : T.Bounded) (x) :
    H.wind c l T (B.cls x) = H.draft c l T x.val := by
  apply B.read_cls
  intro y z g e
  obtain ⟨a, b, lo, hi⟩ := h
  have h : T.Bounded := ⟨a, b, lo, hi⟩
  have m : B.massLim l y.val = B.massLim l z.val := by
    rw [← B.ν_cls, ← B.ν_cls, e]
  change y.val ≤ z.val at g
  have u := H.draft_inc hc l (Score.bounded_constant a) h lo g
  have v := H.draft_inc hc l h (Score.bounded_constant b) hi g
  simp only [draft_constant _ hc, m, sub_self] at u v
  linarith

theorem lim_rate_rep (hc : 0 < c) (l) (h : T.Bounded) (x : B.Rep) :
    Tendsto (fun n => H.rate c l T n (x.val n)) sky (𝓝 (H.wind c l T (B.cls x))) := by
  rw [wind_cls _ hc _ h]
  exact H.lim_rate hc _ h _

theorem wind_constant (hc : 0 < c) (l k x) :
    H.wind c l (.constant k) x = k * B.ν l x := by
  obtain ⟨_, rfl⟩ := B.onto x
  rw [wind_cls _ hc _ (Score.bounded_constant _), draft_constant _ hc, B.ν_cls]

theorem wind_inc (hc : 0 < c) (l) (h : T.Bounded) (j : U.Bounded) (e : T ≤ U)
    {x y} (g : x ≤ y) :
    H.wind c l T y - H.wind c l T x ≤ H.wind c l U y - H.wind c l U x := by
  obtain ⟨_, _, g', rfl, rfl⟩ := B.onto_le g
  simpa [wind_cls _ hc _ h, wind_cls _ hc _ j] using H.draft_inc hc l h j e g'

theorem rate_right (c l T n y) :
    H.rate c l T n ((H.e n).right y) =
      (A.F n).μ l ⊤ * ((mass (C.a l) (T.scale (air c n)) y - rk y) / (C.a l * air c n)) := by
  have e : (H.e n).rect ⊤ y = (H.e n).right y := by simp
  rw [← e, rate, rect_mass, blow, mass_tensor _ (C.a_ne _), Legs.μ]
  ring

theorem wind_right (hc : 0 < c) (l) (h : T.Bounded) (y) :
    H.wind c l T (H.right y) = B.ν l ⊤ * T.pair (.ind y) := by
  rw [H.total]
  exact tendsto_nhds_unique (H.lim_rate_rep hc l h (H.rightRep y))
    (((A.lim_ν l ⊤).mul (lim_mass_first (C.a_ne l) h (lim_air c) (air_pos hc) y)).congr
      (fun n => (H.rate_right c l T n y).symm))

theorem wind_top (hc : 0 < c) (l) (h : T.Bounded) :
    H.wind c l T ⊤ = B.ν l ⊤ * T.mean := by
  simpa using H.wind_right hc l h ⊤

theorem wind_bot (hc : 0 < c) (l) (h : T.Bounded) :
    H.wind c l T ⊥ = 0 := by simpa using H.wind_right hc l h ⊥

theorem wind_scale (hc : 0 < c) (l) (h : T.Bounded) (x) :
    c * H.wind c l T x = H.wind 1 l (T.scale c) x := by
  obtain ⟨x, rfl⟩ := B.onto x
  refine Eq.symm (tendsto_nhds_unique (H.lim_rate_rep zero_lt_one l (h.scale c) x)
    (((H.lim_rate_rep hc l h x).const_mul c).congr (fun n => ?_)))
  rw [rate, rate, blow, blow, Score.scale_scale _ hc.le (air_pos zero_lt_one _).le]
  have e : air 1 n * c = air c n := by unfold air; ring
  rw [← e, ← mul_assoc, ← div_div, mul_div_cancel₀ _ hc.ne']

end Fresh
end OAI.Optimization.Langlands.Thermal
