module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Acoustic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Damping on a scene

On a mesh fine in a basic quotient at resolution exp(-4P), ray and
phase movement at slots with d |time| ≤ P is tiny. Uniform as P grows;
in particular for both arm horizons and broadcast pixel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Filter

namespace Score

open Analysis.Langlands

variable {S : Song K} (C : Score S)

lemma abs_rate (s) : |C.rate s| = C.d := by cases s <;> simp [rate]

lemma rate_bound (s) {t L : ℝ} (h : C.d * |t| ≤ L) :
    C.rate s*t ≤ L :=
  (LE.le.trans (le_abs_self _) (by rwa [abs_mul, abs_rate]))

lemma scale_bound (s) {t L : ℝ} (h : C.d * |t| ≤ L) :
    C.scale s t ≤ exp L := exp_le_exp.mpr (C.rate_bound s h)

private lemma exp_lip {a b P : ℝ} (ha : a ≤ P) (hb : b ≤ P) :
    |exp a - exp b| ≤ exp P * |a-b| := by
  have h {a b : ℝ} (ha : a ≤ P) :
      exp a - exp b ≤ exp P * |a-b| := by
    calc
      _ = exp a * (1 - exp (b-a)) := by rw [mul_sub, ← exp_add]; ring_nf
      _ ≤ exp a * |a-b| := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact (by linarith [Real.add_one_le_exp (b-a)] : _ ≤ a-b).trans (le_abs_self _)
      _ ≤ _ := by gcongr
  rw [abs_sub_le_iff]
  exact ⟨h ha, by rw [abs_sub_comm]; exact h hb⟩

private lemma scaled_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Side) {P r t t' A B : ℝ}
    (ht : C.d*|t| ≤ P) (ht' : C.d*|t'| ≤ P)
    (he : |t'-t| ≤ r) {v v' : E} (hv : ‖v‖ ≤ A) (hd : ‖v'-v‖ ≤ B * r) :
    ‖C.scale s t' • v' - C.scale s t • v‖ ≤
      (B+C.d*A)*exp P*r := by
  have hs := exp_lip (C.rate_bound s ht') (C.rate_bound s ht)
  rw [← mul_sub, abs_mul, C.abs_rate] at hs
  calc
    _ ≤ ‖C.scale s t' • v' - C.scale s t' • v‖ +
        ‖C.scale s t' • v - C.scale s t • v‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ exp P * (B*r) + exp P * (C.d*r) * A := by
      rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (C.scale_pos ..).le, Real.norm_eq_abs]
      have hr := (abs_nonneg _).trans he
      exact add_le_add
        (mul_le_mul (C.scale_bound s ht') hd (norm_nonneg _) (exp_pos _).le)
        (mul_le_mul (hs.trans (by gcongr)) hv (norm_nonneg _) (by positivity))
    _ = _ := by ring

lemma ray_bound (s) {z : TimeGroup K} (hz : z.2 ∈ C.D)
    {L : ℝ} (ht : C.d*|z.1.toAdd| ≤ L) :
    ‖C.ray s z‖ ≤ exp L * √S.τ.dim := by
  rw [ray, norm_smul, Real.norm_of_nonneg (C.scale_pos ..).le, C.V.norm_v hz]
  gcongr; exact C.scale_bound s ht

/-- Movement, allowing different ribbon shifts. -/
structure Echo (g x y : K) (ε : ℝ) : Prop where
  coord : ‖C.V.v x - C.V.v y‖ ≤ ε
  phase (i) : ‖S.phase g x ^ S.freq i - S.phase g y ^ S.freq i‖ ≤ ε

/-- Uniform bounds on near displacements, coordinate (global),
scaled coordinate (within window). -/
structure Damped (q : LieQuotient K) (P : ℝ) : Prop where
  coord {z z'} (h : near q (exp (-4*P)) z z') :
    ‖C.V.v z'.2 - C.V.v z.2‖ ≤ exp (-P)
  echo {z z'} (h : near q (exp (-4*P)) z z')
    (g : K) (ha : g⁻¹*z.2 ∈ S.H) (hb : g⁻¹*z'.2 ∈ S.H) :
    C.Echo g z.2 z'.2 (exp (-P))
  ray (s : Side) {z z'} (h : near q (exp (-4*P)) z z')
    (hz : z.2 ∈ C.D)
    (ht : C.d*|z.1.toAdd| ≤ P) (ht' : C.d*|z'.1.toAdd| ≤ P) :
    ‖C.ray s z' - C.ray s z‖ ≤ exp (-P)
  packet {z z'} (h : near q (exp (-4*P)) z z')
    (g : K) (ha : g⁻¹*z.2 ∈ S.H) (hb : g⁻¹*z'.2 ∈ S.H)
    (ht : C.d*|z.1.toAdd| ≤ P) (ht' : C.d*|z'.1.toAdd| ≤ P) (i : Fin S.n) :
    ‖C.α g z' i - C.α g z i‖ ≤ exp (-P)

private lemma absorb (A : ℝ) :
    ∀ᶠ P : ℝ in atTop, A*exp P*exp (-4*P) ≤ exp (-P) := by
  apply Growth.atTopReal
  intro U _ h
  growth [h]

lemma damped {q : LieQuotient K} (hq : Heard S q) :
    ∀ᶠ P in atTop, C.Damped q P := by
  obtain ⟨δ, hδ, B, hB, h⟩ := hq.lipschitz C
  have r : ∀ᶠ P : ℝ in atTop, exp (-4*P) ≤ δ := by
    apply Growth.atTopReal
    intro U _ h
    growth [h, hδ]
  filter_upwards [eventually_ge_atTop 0, r, absorb B, absorb (B+C.d*√S.τ.dim), absorb (B+C.d*1)]
    with P hp hr hb hv ha
  have h' := @h _ (exp_pos _) hr
  have hb' : B*exp (-4*P) ≤ exp (-P) :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (one_le_exp hp)) (exp_pos _).le).trans hb
  constructor
  · exact fun h => (h' h).1.trans hb'
  · intro z z' h g h1 h2
    constructor
    · rw [norm_sub_rev]; exact (h' h).1.trans hb'
    · intro i
      rw [norm_sub_rev]; exact ((h' h).2 g h1 h2 i).trans hb'
  · intro s z z' h hz ht ht'
    exact (C.scaled_move s ht ht' h.time (C.V.norm_v hz).le (h' h).1).trans hv
  · intro z z' h g h1 h2 ht ht' i
    unfold α
    rw [← Complex.real_smul, ← Complex.real_smul]
    exact (C.scaled_move C.pos ht ht' h.time (S.norm_power ..).le
      ((h' h).2 g h1 h2 i)).trans ha

variable {C} {g x y z : K} {ε η : ℝ}

lemma Echo.trans (h : C.Echo g x y ε) (k : C.Echo g y z η) : C.Echo g x z (ε+η) where
  coord := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h.coord k.coord)
  phase i := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (h.phase i) (k.phase i))

lemma Echo.mono (h : C.Echo g x y ε) (he : ε ≤ η) : C.Echo g x y η :=
  ⟨h.coord.trans he, fun i => (h.phase i).trans he⟩

open Angular

lemma Echo.rotates {N k n : ℕ} (hr : N ∣ 5^k) (s : Side)
    {z : TimeGroup K} (h : C.Echo g z.2 y ε)
    (U : Point C.r →ₗᵢ[ℝ] Point C.r)
    (hU : U (C.O.wave (S.phase g y)) = C.V.v y)
    (hb : C.scale s z.1.toAdd * ((√S.n+1)*ε) ≤ 1/(n : ℝ)^2) :
    Rotates n (fun x => (U (WithLp.toLp _ x)).ofLp)
      (if s = C.pos then (C.packet hr g z).A C.O.ω else (C.packet hr g z).B C.O.ω)
      (C.ray s z).ofLp := by
  rw [model]
  constructor
  · intro x y
    rw [← inner_point, U.inner_map_map, inner_point]
  · intro i
    have hp := C.O.rotation_perturb U (S.norm_phase ..) (S.norm_phase ..)
      ((norm_nonneg _).trans h.coord) h.phase h.coord hU (C.scale s z.1.toAdd)
    rw [abs_of_pos (C.scale_pos ..)] at hp
    exact (Outline.coord_bound _ i).trans (hp.trans hb)

end Score
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
