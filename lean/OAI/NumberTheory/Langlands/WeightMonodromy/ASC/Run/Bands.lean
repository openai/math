module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Geometric estimates for the ASC run
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

open Real _root_.MeasureTheory

variable {K : Sky} {b c : Plate} {s : Side} {k : Knobs}

theorem thick_apply (b : Plate) (s : Side) (x : K.Z) :
    (b.X K s).thick x =
      if x.1.toAdd ∈ Set.Ioc b.lo b.hi then max b.a 0 else 0 := by
  simp [Plate.X, Profile.slab, Profile.coe_bar, Set.indicator]

theorem in_plate {x : K.Z} (hx : (b.X K s).thick x ≠ 0) :
    x.1.toAdd ∈ Set.Ioc b.lo b.hi := by
  rw [thick_apply] at hx
  exact of_not_not fun h => hx (ite_eq_right h)

theorem bands_apart (sep : b.hi ≤ c.lo) (s t : Side) :
    (b.X K s).Apart (c.X K t) :=
  .of_forall fun _ => or_iff_not_imp_left.mpr fun hb => of_not_not fun hc =>
    (in_plate hc).1.not_ge ((in_plate hb).2.trans sep)

theorem band_short (h : b.hi ≤ b.lo + 1/10) :
    (b.X K s).Short :=
  ⟨b.lo, .of_forall fun _ hx => ⟨(in_plate hx).1.le, (in_plate hx).2.trans h⟩⟩

theorem thick_mass (hle : b.lo ≤ b.hi) (ha : 0 ≤ b.a) (s : Side) :
    (b.X K s).thick.mass = (b.hi - b.lo) * b.a := by
  simp [Plate.X, Profile.mass_slab, ha, hle]

private theorem moment_bound (hle : b.lo ≤ b.hi) (ha : 0 ≤ b.a)
    {u v : ℝ} (lo : u ≤ b.U) (hi : exp b.hi ≤ v) :
    (b.X K .high).mass ∈
      Set.Icc ((b.hi - b.lo) * (u*b.a)) ((b.hi - b.lo) * (v*b.a)) := by
  let f := (b.X K .high).thick
  change f.moment ∈ _
  rw [Profile.moment_eq_mass_weight]
  have e (w : ℝ) : (b.hi - b.lo) * (w*b.a) = w * f.mass := by
    rw [thick_mass hle ha]
    ring
  rw [e u, e v]
  constructor
  · unfold Profile.mass
    rw [← integral_const_mul]
    apply integral_mono (f.integrable.const_mul _) (f.weight 1).integrable
    intro x
    rw [Profile.weight_apply, one_mul]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right
      (lo.trans (exp_le_exp.mpr (in_plate hx).1.le)) (f.nonneg_apply x)
  · unfold Profile.mass
    rw [← integral_const_mul]
    apply integral_mono (f.weight 1).integrable (f.integrable.const_mul _)
    intro x
    rw [Profile.weight_apply, one_mul]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (in_plate hx).2).trans hi) (f.nonneg_apply x)

theorem exp_small : exp (1/10) ≤ 2 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem Knobs.area_age (k : Knobs) : exp k.T * k.a = k.s :=
  mul_div_cancel₀ _ (exp_pos _).ne'

namespace High

variable (h : High k b)
include h

theorem thin : b.hi ≤ b.lo + 1/10 := h.hi.trans (by gcongr; exact h.lo)

theorem width : b.hi - b.lo ≤ 1/10 := sub_le_iff_le_add'.mpr h.thin

theorem short : (b.X K s).Short := band_short h.thin

theorem top : exp b.hi ≤ 2 * exp k.T := calc
  _ ≤ exp (k.T + 1/10) := exp_le_exp.mpr h.hi
  _ = exp (1/10) * exp k.T := by rw [exp_add, mul_comm]
  _ ≤ _ := by gcongr; exact exp_small

variable (t : Tune k)
include t

theorem age_pos : 0 < b.a := h.age.symm ▸ t.a

theorem unit_le : b.U * b.a ≤ 2*k.s := by
  rw [h.age, ← k.area_age, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr h.le).trans h.top) t.a.le

theorem μ : (b.X K s).thick.mass ≤ k.a := by
  rw [thick_mass h.le (h.age_pos t).le, h.age]
  exact mul_le_of_le_one_left t.a.le (h.width.trans (by norm_num))

theorem ν :
    (b.X K .high).mass ∈ Set.Icc ((b.hi - b.lo)*k.s) ((b.hi - b.lo)*(2*k.s)) := by
  have e := moment_bound (K := K) h.le (h.age_pos t).le (exp_le_exp.mpr h.lo) h.top
  rw [h.age, mul_assoc 2, k.area_age] at e
  exact e

theorem mass : (b.X K .high).mass ≤ k.s := by
  apply (h.ν t).2.trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left t.s.le (by linarith only [h.width])

theorem mass_zero (empty : b.hi = b.lo) : (b.X K .high).mass = 0 := by
  apply le_antisymm ((h.ν t).2.trans (by simp [empty]))
  exact Shape.mass_nonneg _

/-- Winding price upper bound for any such plate. -/
theorem price {r : ℝ} (hr : 0 ≤ r) (p : ℝ) :
    b.cap k.C k.B k.τ r p ≤ k.price r p := by
  unfold Plate.cap Knobs.price
  have pref : 0 ≤ k.C * r * (k.B / p)^4 * b.a := by positivity [t.c, h.age_pos t]
  rw [← h.age]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.unit_le t) t.tau.2) pref

end High

namespace Cell

variable (h : Cell k b) (t : Tune k)
include h t

theorem ok : b.OK :=
  ⟨h.age_pos t, sub_pos.mp (h.width.symm ▸ t.l), h.thin⟩

theorem weight : (b.X K .high).mass ∈ Set.Icc (k.ℓ*k.s) (k.ℓ*(2*k.s)) := by
  rw [← h.width]
  exact h.ν t

theorem pos : 0 < (b.X K .high).mass :=
  lt_of_lt_of_le (mul_pos t.l t.s) (h.weight t).1

theorem energy (sky : SkyBound K k.C) : (b.X K .high).energy ≤ k.energy := by
  apply (sky.energy _ _ (h.ok t)).trans
  unfold Knobs.energy
  rw [sq, ← mul_assoc b.U, ← h.age]
  gcongr _ * (?_ * _)
  · exact t.c.le
  · exact (h.age_pos t).le
  · exact h.unit_le t

end Cell

namespace Low

variable (h : Low k b)
include h

theorem top : exp b.hi ≤ 3 :=
  (exp_le_exp.mpr h.hi).trans (exp_small.trans (by norm_num))

theorem freq : b.U ∈ Set.Icc (1/3) 3 := by
  refine ⟨le_trans ?_ (exp_le_exp.mpr h.lo), (exp_le_exp.mpr h.le).trans h.top⟩
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (exp_small.trans (by norm_num))

variable (t : Tune k)
include t

theorem age_pos : 0 < b.a := h.age.symm ▸ t.r

theorem thin : b.hi ≤ b.lo + 1/10 := by
  apply sub_le_iff_le_add'.mp
  exact (h.width.trans t.short).trans (by norm_num)

theorem short : (b.X K s).Short := band_short (h.thin t)

theorem ok (lt : b.lo < b.hi) : b.OK :=
  ⟨h.age_pos t, lt, h.thin t⟩

theorem wind : k.C * b.U ≤ k.τ :=
  calc
    _ ≤ k.C * 10 := mul_le_mul_of_nonneg_left (h.freq.2.trans (by norm_num)) t.c.le
    _ ≤ _ := by rw [mul_comm]; exact t.tau.1

theorem μ : (b.X K .low).mass ≤ k.r := by
  change (b.X K .low).thick.mass ≤ _
  rw [thick_mass h.le (h.age_pos t).le, h.age]
  exact mul_le_of_le_one_left t.r.le ((h.width.trans t.short).trans (by norm_num))

theorem ν :
    (b.X K .high).mass ∈ Set.Icc ((b.hi - b.lo)*(k.r/3)) (3*k.r) := by
  have e := moment_bound (K := K) h.le (h.age_pos t).le h.freq.1 h.top
  rw [h.age, one_div_mul_eq_div] at e
  refine ⟨e.1, e.2.trans (mul_le_of_le_one_left (by positivity [t.r]) ?_)⟩
  exact (h.width.trans t.short).trans (by norm_num)

theorem off (sky : SkyBound K k.C) (hi : High k c) :
    Off (c.X K .high) (b.X K s) :=
  ⟨sky.regular _ _, h.short t,
   (bands_apart (h.hi.trans ((le_trans (by norm_num) t.big).trans hi.lo)) _ _).symm⟩

end Low

theorem Cell.off (hc : Cell k c) (sky : SkyBound K k.C) (sep : b.hi ≤ c.lo) :
    Off (b.X K .high) (c.X K .high) :=
  ⟨sky.regular _ _, hc.short, bands_apart sep _ _⟩

theorem Cell.station_width (h : Cell k b) (p) :
    (station k b p).hi - (station k b p).lo = k.ℓ := by
  simp [station, h.width]

namespace Ready

open ArithmeticGeometry.Langlands

variable {S : Static} {I : Type} [Fintype I] {F : Surface K S} {P : Palette S K.G I}
  {E : Engine F P} {q : I → Nat.Primes} (h : Ready k E q)
include h

theorem qs (i : I) : log (q i).val ∈ Set.Icc k.T (k.T + 1/100) :=
  Pack.mem_band.mp (h.trial.banded i)

theorem mem_band (i : I) : q i ∈ k.band :=
  Pack.mem_band.mpr
    ⟨le_trans (by simp) (h.qs i).1, (h.qs i).2.trans (by gcongr; norm_num)⟩

theorem low (hc : Cell k b) (i : I) : Low k (station k b (q i)) where
  age := rfl
  width := (hc.station_width _).le
  le := sub_le_sub_right hc.le _
  lo := by dsimp [station]; linarith only [hc.lo, (h.qs i).2]
  hi := by dsimp [station]; linarith only [hc.hi, (h.qs i).1]

theorem mass_le (hc : Cell k b) (i : I) :
    k.mass ≤ ((station k b (q i)).X K .high).mass := by
  have e := ((h.low hc i).ν (K := K) h.toTune).1
  rw [hc.station_width] at e
  exact e

theorem on (hb : High k b) (hc : Low k c) {p} (hp : p ∈ k.band) :
    (shot p).On (b.X K .high) (c.X K s) :=
  ⟨⟨h.trial.good _ hp, Nat.zero_lt_one⟩, hb.short, hc.short h.toTune⟩

theorem star (hc : Cell k b) :
    Shot.Star (shot ∘ q) (b.X K .high) (fun i => (station k b (q i)).X K .high) :=
  ⟨fun i => h.on hc.toHigh (h.low hc i) (h.mem_band i), h.trial.distinct⟩

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
