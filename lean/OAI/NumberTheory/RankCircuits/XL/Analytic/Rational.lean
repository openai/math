module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.RealPlace
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Paint
public import OAI.NumberTheory.RankCircuits.XL.Auto.GammaCompat
public import OAI.NumberTheory.RankCircuits.XL.Auto.Line

/-!
# Rational action on the modular function field

The action is by precomposition with the inverse (we always use weight
zero with **no determinant factor**). Include q-expansion formulas for
affine changes of variable.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto Filter

/-- Explicit affine parameters for an upper triangular transformation. -/
structure Line (u : QG) (a b : ℚ) : Prop where
  pos : 0 < a
  upper : u.m.c = 0
  act (τ : ℍ) : ((u • τ : ℍ) : ℂ) = a * (τ : ℂ) + b

lemma line_of_upper (u : QG) (h : u.m.c = 0) : Line u (u.m.a / u.m.d) (u.m.b / u.m.d) := by
  have hp := u.pos
  rw [GL2.val_det, h, mul_zero, sub_zero] at hp
  refine ⟨div_pos_iff.mpr (mul_pos_iff.mp hp), h, fun τ => ?_⟩
  rw [coe_QG_smul, h]
  push_cast
  ring

/-- Phase in the q-variable of width N. -/
def phase (b : ℚ) (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * b / N)) (Complex.exp_ne_zero _)

variable {N M : ℕ} {u : QG} {a b : ℚ}

lemma Line.param (h : Line u a b) (d : ℕ)
    (hd : a / (N : ℚ) = (d : ℚ) / M) (τ : ℍ) :
    q N (u • τ) = phase b N * q M τ ^ d := by
  have h' : (a : ℂ) / N = (d : ℂ) / M := by
    simpa using congrArg (fun r : ℚ => (r : ℂ)) hd
  simp only [q, Function.Periodic.qParam, h.act, phase, Units.val_mk0,
    Complex.ofReal_natCast, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  linear_combination 2 * Real.pi * Complex.I * (τ : ℂ) * h'

variable {f : ℍ → ℂ}

lemma Line.expansion (h : Line u a b) (d : ℕ+)
    (hd : a / (N : ℚ) = (d : ℚ) / M)
    {s} (hs : HasExpansion N f s) :
    HasExpansion M (fun τ => f (u • τ))
      (LaurentSeries.expand d (LaurentSeries.rescale (phase b N) s)) := by
  filter_upwards [(tendsto_QG_smul h.upper).eventually hs] with τ ht
  rw [LaurentSeries.hasSumAt_expand, LaurentSeries.hasSumAt_rescale, ← h.param d hd]
  exact ht

lemma positive_ratio {r : ℚ} (hr : 0 < r) : ∃ d m : ℕ+, r = (d : ℚ) / m := by
  have hn := Rat.num_pos.mpr hr
  refine ⟨⟨r.num.toNat, by omega⟩, ⟨r.den, r.den_pos⟩, ?_⟩
  change r = (r.num.toNat : ℚ) / r.den
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]

variable [NeZero N] [NeZero M]

lemma Line.slow (h : Line u a b) (hf : Expands N f) :
    Slow (fun τ => f (u • τ)) := by
  obtain ⟨d, m, e⟩ := positive_ratio
    (div_pos h.pos (Nat.cast_pos.mpr (NeZero.pos N)))
  exact (h.expansion d e hf.has).expands.slow

open scoped OnePoint in
lemma factor_sg (g : QG) : ∃ γ u, sgQ γ * u = g ∧ u.m.c = 0 := by
  obtain ⟨γ, h⟩ := exists_sgQ_infty (g • (∞ : Auto.P))
  exact ⟨γ, _, mul_inv_cancel_left .., (QG.smul_infty_eq _).mp
    (by rw [mul_smul, ← h, inv_smul_smul])⟩

lemma weak_fixed (hf : Weak N 0 f) {g : QG} (hg : g ∈ GammaQ N) (τ : ℍ) :
    f (g • τ) = f τ := by
  rw [GammaQ_eq] at hg
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [sgQ_smul, ← slash_weight_zero f, hf.fixed γ hγ]

lemma weak_slow (hf : Weak N 0 f) (g : QG) : Slow (fun τ => f (g • τ)) := by
  obtain ⟨γ, u, rfl, hu⟩ := factor_sg g
  simpa only [mul_smul, sgQ_smul, slash_weight_zero] using
    (line_of_upper u hu).slow (hf.expansions γ)

lemma weak_pre (hf : Weak N 0 f) (g : QG)
    (hg : ∀ y ∈ GammaQ M, g * y * g⁻¹ ∈ GammaQ N) :
    Weak M 0 (fun τ => f (g • τ)) := by
  refine .mkSlow ?_ (hf.holo.comp (mdiff_QG_smul g)) (fun γ => ?_)
  · intro γ hγ
    funext τ
    rw [slash_weight_zero]
    simpa only [mul_smul, inv_smul_smul, sgQ_smul] using
      weak_fixed hf (hg _ ((GammaQ_compat ..).mpr hγ)) (g • τ)
  · convert weak_slow hf (g * sgQ γ) using 1
    ext τ
    rw [slash_weight_zero, mul_smul, sgQ_smul]

lemma Works.pre (h : Works f) (g : QG) : Works (fun τ => f (g • τ)) := by
  obtain ⟨m, _, hf⟩ := h.level
  obtain ⟨n, hn, hg⟩ := GammaQ.exists_conj g m
  have : NeZero n := ⟨hn⟩
  exact works (weak_pre hf g hg)

lemma exists_pre (g : QG) :
    ∃ φ : X →+* X, ∀ x, Light x → φ x = shape (fun τ => face x (g • τ)) := by
  let pre : (ℍ → ℂ) →+* (ℍ → ℂ) :=
    { toFun := fun f τ => f (g • τ)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let F := pre.comp animate.toRingHom
  have works (x : lightAlg) : Works (F x) := (Light.works x.prop).pre _
  let ψ : lightAlg →+* X :=
    { toFun := fun x => shape (F x)
      map_zero' := by rw [map_zero, shape_zero]
      map_one' := by rw [map_one, shape_one]
      map_add' := fun x y => by rw [map_add, (works x).shape_add (works y)]
      map_mul' := fun x y => by rw [map_mul, (works x).shape_mul (works y)] }
  have inj : Function.Injective ψ := by
    intro x y e
    have h := (works x).eq (works y) e
    apply Subtype.ext
    apply Light.eq x.prop y.prop
    funext τ
    have hz : face x (g • g⁻¹ • τ) = face y (g • g⁻¹ • τ) := congrFun h _
    rwa [smul_inv_smul] at hz
  obtain ⟨φ, hφ⟩ := lift_map ψ inj
  exact ⟨φ, fun x h => hφ ⟨x, h⟩⟩

/-- Left rational action. -/
def ratAct (g : QG) : X →+* X := (exists_pre g⁻¹).choose

lemma ratAct_shape (g : QG) (hf : Works f) :
    ratAct g (shape f) = shape (fun τ => f (g⁻¹ • τ)) := by
  rw [ratAct, (exists_pre _).choose_spec _ hf.light, hf.face_shape]

lemma Light.rat {x} (hx : Light x) (g : QG) : Light (ratAct g x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [ratAct_shape g hf]
  exact (hf.pre _).light

lemma Light.face_rat {x} (hx : Light x) (g : QG) :
    face (ratAct g x) = fun τ => face x (g⁻¹ • τ) := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [ratAct_shape g hf, hf.face_shape]
  exact (hf.pre _).face_shape

lemma ratAct_const (g : QG) (c : ℂ) : ratAct g (constX c) = constX c := by
  rw [← shape_const, ratAct_shape g (.const _)]

lemma hom_induction (x : X) {P : X → Prop}
    (sh : ∀ f, Works f → P (shape f))
    (div : ∀ a b, P a → P b → P (a/b)) : P x := by
  obtain ⟨_, _, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, _, rfl⟩ := light_surj x
  exact div _ _ (sh _ ha) (sh _ hb)

lemma ratAct_mul (g h : QG) (x : X) : ratAct (g*h) x = ratAct g (ratAct h x) := by
  induction x using hom_induction with
  | sh f hf =>
      rw [ratAct_shape _ hf, ratAct_shape _ hf, ratAct_shape _ (hf.pre _)]
      simp only [mul_inv_rev, mul_smul]
  | div a b ha hb => rw [map_div₀, ha, hb, map_div₀, map_div₀]

lemma ratAct_one (x : X) : ratAct 1 x = x := by
  induction x using hom_induction with
  | sh f hf => rw [ratAct_shape _ hf]; simp
  | div a b ha hb => rw [map_div₀, ha, hb]

lemma ratAct_scalar (u : ℚˣ) (x : X) : ratAct (QG.scalar u) x = x := by
  induction x using hom_induction with
  | sh f hf =>
      rw [ratAct_shape _ hf]
      simp only [← map_inv, scalar_QG_smul]
  | div a b ha hb => rw [map_div₀, ha, hb]

lemma ratAct_fixed {x : X} (hx : x ∈ full N) {g : QG} (hg : g ∈ GammaQ N) :
    ratAct g x = x := by
  refine full_induction hx (P := fun x => ratAct g x = x) ?_ ?_ ?_ ?_
  · intro f hf
    rw [ratAct_shape _ (works hf), show (fun τ => f (g⁻¹ • τ)) = f from
      funext (weak_fixed hf (inv_mem hg))]
  · intro _ _ h h'; rw [map_add, h, h']
  · intro _ _ h h'; rw [map_mul, h, h']
  · intro _ h; rw [map_inv₀, h]

/-- Has q-expansion s at width N. -/
def Reads (N : ℕ) [NeZero N] (x : X) (s : ℂ⸨X⸩) : Prop :=
  qxp x = widen N s

namespace Reads

variable {x y : X} {s t : ℂ⸨X⸩}

lemma unique (h : Reads N x s) (h' : Reads N x t) : s = t :=
  widen_inj N (h.symm.trans h')

lemma eq (h : Reads N x s) (h' : Reads N y s) : x = y :=
  qxp_inj (h.trans h'.symm)

lemma const (c : ℂ) : Reads N (constX c) (HahnSeries.C c) := by
  rw [Reads, qxp_constX, widen_C]

lemma add (h : Reads N x s) (h' : Reads N y t) : Reads N (x+y) (s+t) := by
  rw [Reads, map_add, map_add, h, h']

lemma mul (h : Reads N x s) (h' : Reads N y t) : Reads N (x*y) (s*t) := by
  rw [Reads, map_mul, map_mul, h, h']

lemma pow (h : Reads N x s) (n : ℕ) : Reads N (x^n) (s^n) := by
  rw [Reads, map_pow, map_pow, h]

lemma inv (h : Reads N x s) : Reads N x⁻¹ s⁻¹ := by
  rw [Reads, map_inv₀, map_inv₀, h]

lemma div (h : Reads N x s) (h' : Reads N y t) : Reads N (x/y) (s/t) := by
  rw [Reads, map_div₀, map_div₀, h, h']

lemma expand (h : Reads N x s) (d : ℕ+) :
    Reads (N * d) x (LaurentSeries.expand d s) := by
  rw [Reads, widen_expand, h]

lemma coeff (h : Reads N x s) (i : ℤ) :
    (qxp x).coeff (expn N i) = s.coeff i := by
  rw [h, widen_coeff]

lemma ne (h : Reads N x s) : s ≠ 0 ↔ x ≠ 0 := by
  rw [← map_ne_zero (widen N), ← h, map_ne_zero]

lemma based_iff (h : Reads N x s) (K) : x ∈ based K ↔ ∀ i, s.coeff i ∈ K := by
  rw [mem_based, h]
  constructor
  · exact fun hk i => by rw [← widen_coeff (N := N)]; exact hk _
  · intro hk r
    by_cases hr : r ∈ Set.range (expn N)
    · obtain ⟨i, rfl⟩ := hr
      rw [widen_coeff]
      exact hk i
    rw [widen_out _ hr]
    exact zero_mem _

lemma of_shape (hf : Weak N 0 f) : Reads N (shape f) (expansion N f) :=
  shape_qxp hf

lemma of_has (hf : Works f) (hs : HasExpansion N f s) :
    Reads N (shape f) s := by
  obtain ⟨m, _, hw⟩ := hf.level
  exact (shape_qxp hw).trans (widen_eq hw.has hs)

end Reads

lemma reads {x : X} (hx : x ∈ full N) : ∃ s, Reads N x s :=
  full_induction hx (P := fun x => ∃ s, Reads N x s)
    (fun _ hf => ⟨_, .of_shape hf⟩)
    (by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.add h'⟩)
    (by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.mul h'⟩)
    (by rintro _ ⟨_, h⟩; exact ⟨_, h.inv⟩)

lemma Line.reads (h : Line u⁻¹ a b) (d : ℕ+)
    (hd : a / (N : ℚ) = (d : ℚ) / M)
    {x} (hx : x ∈ full N) {s} (hs : Reads N x s) :
    Reads M (ratAct u x) (LaurentSeries.expand d (LaurentSeries.rescale (phase b N) s)) := by
  let φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩ := (LaurentSeries.expand d).comp (LaurentSeries.rescale (phase b N))
  suffices hh : ∃ s, Reads N x s ∧ Reads M (ratAct u x) (φ s) by
    obtain ⟨t, ht, ht'⟩ := hh
    exact hs.unique ht ▸ ht'
  refine full_induction hx (P := fun x => ∃ s, Reads N x s ∧ Reads M (ratAct u x) (φ s))
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [ratAct_shape _ (works hf)]
    exact ⟨_, .of_shape hf, .of_has ((works hf).pre _) (h.expansion d hd hf.has)⟩
  · rintro _ _ ⟨_, h₁, h₂⟩ ⟨_, h₃, h₄⟩
    exact ⟨_, h₁.add h₃, by rw [map_add, map_add]; exact h₂.add h₄⟩
  · rintro _ _ ⟨_, h₁, h₂⟩ ⟨_, h₃, h₄⟩
    exact ⟨_, h₁.mul h₃, by rw [map_mul, map_mul]; exact h₂.mul h₄⟩
  · rintro _ ⟨_, h₁, h₂⟩
    exact ⟨_, h₁.inv, by rw [map_inv₀, map_inv₀]; exact h₂.inv⟩

lemma ex_expn (x : X) (r : ℚ) :
    ∃ N, ∃ _ : NeZero N, x ∈ full N ∧ ∃ i, expn N i = r := by
  obtain ⟨m, hm, hx⟩ := full_cover x
  refine ⟨r.den * m, ⟨(Nat.mul_pos r.den_pos hm).ne'⟩, full_mono (dvd_mul_left ..) hx,
    r.num * m, ?_⟩
  rw [expn_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _
    (by positivity), Rat.num_div_den]

lemma Line.coeff (h : Line u⁻¹ a b) (x : X) (r : ℚ) :
    (qxp (ratAct u x)).coeff (a*r) =
      Complex.exp (2 * Real.pi * Complex.I * b * r) * (qxp x).coeff r := by
  obtain ⟨n, _, hx, i, rfl⟩ := ex_expn x r
  obtain ⟨d, m, hd⟩ := positive_ratio
    (div_pos h.pos (Nat.cast_pos.mpr (NeZero.pos n)))
  obtain ⟨s, hs⟩ := FieldChart.reads hx
  have e : a * expn n i = expn m ((d : ℤ) * i) := by
    rw [expn_apply, expn_apply, Int.cast_mul, Int.cast_natCast]
    linear_combination (i : ℚ) * hd
  rw [e, (h.reads d hd hx hs).coeff, LaurentSeries.coeff_expand_mul,
    LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, phase, Units.val_mk0,
    ← Complex.exp_int_mul, hs.coeff, expn_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  ring_nf

lemma Line.coeff_b0 (h : Line u⁻¹ a 0) (x : X) (r : ℚ) :
    (qxp (ratAct u x)).coeff (a*r) = (qxp x).coeff r := by
  rw [h.coeff]
  simp

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
