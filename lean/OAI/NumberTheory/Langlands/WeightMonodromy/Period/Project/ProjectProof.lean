module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Project.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Project.GlintOps
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.MasterBounds
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Projectors from integral periods

This is where we construct analytic gates from Witt periods and prove
the evaluation identities.

* At a glint `g`, the matrix used as a unit is `g U`. For tag 1
  calibration, times a (constant) scalar `c`.
* The single-band gate, for shift j, is the coinvariant projection
  of `g φ^{f j} U`. The multi gate is the array of Kummer corrections
  to `g U`.
* For the away coefficient sheet we use just `1` as unit and the
  projected Frobenius power as single-band gate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Project

open Matrix Filter

variable {r : Run} {b : Bool}

local notation "Ct" => Tilt r.P.p (Cp r.P.p)
local notation "S" => r.P.sheet b

lemma exists_aligns (z : Ct) (s : AbsGal r.P.L) (h : ℕ) :
    ∃ u, Aligns r z s u h := by
  refine ⟨(Tilt.kummer z (r.P.base.galMap s)).appr h, dvd_sub_comm.mp ?_⟩
  exact Ideal.mem_span_singleton.mp (PadicInt.appr_spec h _)

def φ (r : Run) (j : ℕ) : AinfC r.P.p →+* AinfC r.P.p :=
  (Witt.frob ^ (r.P.f * j)).toRingHom

def Φ (j : ℕ) : Sq r b →+* Sq r b :=
  (Paint.map _ (φ r j)).mapMatrix

namespace Glint

def turn (g : Glint r) (j : ℕ) : Glint r :=
  ⟨g.twist j, fun a ha => by
    rw [twist_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (g.int a ha)⟩

lemma turn_zero (g : Glint r) : g.turn 0 = g :=
  Glint.ext (RingHom.ext fun a => by
    change g.twist 0 a = _
    rw [twist_apply, mul_zero, pow_zero, pow_one])

lemma turn_witt (g : Glint r) (j) : (g.turn j).witt = g.witt.comp (φ r j) := by
  apply RingHom.ext
  intro x
  apply WittVector.ext
  intro i
  rw [witt, RingHom.comp_apply, witt, WittVector.map_coeff, WittVector.map_coeff,
    φ, ← zpow_natCast, Witt.frob_zpow, zpow_natCast, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Witt.coeff_congr, Witt.pfrobEquiv_pow_apply, map_pow]
  exact Subtype.ext (twist_apply ..)

lemma turn_paint (g : Glint r) (j) (x : Sq r b) :
    (g.turn j).paint x = g.paint (Φ j x) := by
  rw [paint, turn_witt]
  exact Matrix.ext fun _ _ => Paint.map_comp _ _ _

def paintMat (x : Sq r b) : Glint r → Sq r b :=
  fun g => g.paint x

lemma paint_analytic (x : Sq r b) : MakesAnalytic (paintMat x) := by
  intro _ _ g h _ _
  exact Paint.Analytic.of_map (fun i => (g i).witt) (fun a n => h (a.coeff n)) _

end Glint

variable (r b) in
abbrev FamilyW := ℕ → WPeriod r.P (r.P.sheet b)

namespace FamilyW

variable (X : FamilyW r b)

def single : Single r b where
  U y := packet fun i => (y i).paint (X i).U
  band i j := Glint.paintMat (proj (r.P.sheet b).co * Φ j (X i).U)

def coeff : r.Dye b := fun i => Paint.scalar _ ((X i).c 1)

def multi : Multi r b where
  W y := X.coeff • X.single.U y
  color k i g := (X i).block g.witt k.val

local notation "π" => proj (Sheet.co (r.P.sheet b))

lemma hue_zero (y) : X.multi.hue 0 y = X.single.U y := by
  refine tick_ext fun i => ?_
  change (X i).block (y i).witt 0 = _
  rw [WPeriod.block, ite_eq_left rfl, pow_zero, one_mul, one_smul]
  rfl

lemma high (k : r.C.Tags) (y) (hk : k ≠ 0) :
    π * X.multi.hue k y = 0 := by
  refine tick_ext fun i => ?_
  rw [map_mul, tick_proj, map_zero]
  change _ * (X i).block _ k.val = _
  let f := (Paint.ofO r.P.p S).mapMatrix (m := Fin r.P.d)
  have e : π * f (r.P.sheet b).N = 0 := by
    rw [← show f π = π from map_proj _ _, ← map_mul, (r.P.sheet b).proj_N, map_zero]
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show k.val ≠ 0 from fun h => hk (Fin.ext h))
  rw [WPeriod.block, Matrix.mul_smul, hl, pow_succ', ← mul_assoc, ← mul_assoc, e,
    zero_mul, zero_mul, smul_zero]

lemma hue_one (y) :
    X.multi.hue 1 y = r.coeffDye b (fun _ => (r.P.sheet b).N) * X.multi.W y := by
  refine tick_ext fun i => ?_
  rw [map_mul, tick_coeffDye]
  change (X i).block _ _ = _ * tick _ (X.coeff • _)
  have h : (1 : r.C.Tags).val = 1 := Nat.mod_eq_of_lt (Nat.add_lt_add_right r.c.m_pos 1)
  rw [tick_smul, Matrix.mul_smul, WPeriod.block, h, ite_eq_right one_ne_zero, pow_one]
  rfl

lemma analytic (k i) : MakesAnalytic (X.multi.color k i) := by
  intro _ T g hg d e
  change Paint.Analytic T fun x => (X i).block _ k.val d e
  unfold WPeriod.block
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (.mul (.const _) (.sum fun _ _ => .mul (.const _) (Glint.paint_analytic _ T g hg _ _)))

lemma bands (j y) :
    X.single.bands j y = π * X.single.U (fun i => (y i).turn (j i)) := by
  refine tick_ext fun i => ?_
  rw [map_mul, tick_proj]
  change (y i).paint _ = π * ((y i).turn (j i)).paint _
  rw [map_mul, Glint.turn_paint, Glint.paint, map_proj]

structure Valid (z : Ct) (K : ℕ) : Prop where
  ad : (r.P.sheet b).ell = r.P.p
  test (i) : (X i).Valid z K (r.height i b)

variable {X} {z : Tilt r.P.p (Cp r.P.p)} {K : ℕ}
  {y : Family r} {s : Run.Sail r} {j : ℕ → ℕ} {w : Window}

namespace Valid

lemma model (hx : X.Valid z K) (w) (h : Models y j s)
    (u : ℕ → ℕ) (hu : ∀ i, Aligns r z (s i) (u i) (r.height i b)) :
    r.EqAt w (X.single.U (still r) * r.sailDye b s)
      (∑ k : r.C.Tags, ((fun i => u i : r.Dye b) ^ k.val) •
        X.multi.hue k (fun i => (y i).turn (j i))) := by
  refine edge w hx.ad ?_
  filter_upwards [r.height_motion b K] with i hi
  simp only [map_mul, Run.sailDye, tick_coeffDye, map_sum, tick_smul, Pi.pow_apply]
  rw [show tick i (X.single.U (still r)) = (X i).U from Glint.paint_self _]
  exact (hx.test i).move _ (h.clear i) _ ((h.close i).mono (by exact_mod_cast hi))
    _ (hu i) _ (r.c.d_le.trans (Nat.le_succ _))

lemma source (hx : X.Valid z K) (w) (h : Models y j s) :
    r.EqAt w (X.single.bands j y)
      (π * X.single.U (still r) * r.sailDye b s) := by
  choose u hu using fun i => exists_aligns z (s i) (r.height i b)
  intro _ _ F hF
  symm
  rw [mul_assoc, map_mul, hx.model w h u hu F hF, ← map_mul, Finset.mul_sum,
    Finset.sum_eq_single 0]
  · rw [Fin.val_zero, pow_zero, one_smul, X.hue_zero, X.bands]
  · intro k _ hk
    rw [Matrix.mul_smul, X.high _ _ hk, smul_zero]
  · simp

lemma target (hx : X.Valid z K) (j) (h : Admits y w) :
    r.EqAt w (X.single.bands j y)
      (r.coeffDye b (fun i => (r.P.sheet b).power (j i)) * X.single.U y) := by
  refine h.sees.edge hx.ad (Eventually.of_forall fun i => ⟨_, _, rfl, ?_, (hx.test i).frob (j i)⟩)
  rw [map_mul, tick_coeffDye, map_mul]
  congr 1
  exact Matrix.ext fun _ _ => (Paint.map_ofO ..).symm

lemma unit (hx : X.Valid z K) (h : Admits y w) : r.UnitAt w (X.single.U y) := by
  let c : r.Dye b := fun i => Paint.scalar _ ((y i).witt (X i).delta)
  have str : Strong w c := h.strong hx.ad (a := fun i => (X i).delta)
    (fun i j hj => ((hx.test i).low j hj).1)
  have rhs (i) : tick (b := b) i (c • 1) = (y i).paint (Paint.scalar S (X i).delta • 1) := by
    rw [Glint.paint, map_smul', Paint.map_scalar, tick_smul, map_one, map_one]
  let z := packet (fun i => (y i).paint (X i).V)
  intro _ _ F hF
  refine Strong.inv str (z := z) (x := X.single.U y) ?_ ?_ F hF
  · refine h.sees.edge hx.ad (Eventually.of_forall fun i => ⟨_, _, ?_, rhs i, (hx.test i).right⟩)
    rw [map_mul, map_mul]; rfl
  · refine h.sees.edge hx.ad (Eventually.of_forall fun i => ⟨_, _, ?_, rhs i, (hx.test i).left⟩)
    rw [map_mul, map_mul]; rfl

lemma coeff (hx : X.Valid z K) : Strong .second X.coeff := by
  intro _ _ F hF
  have str := (admits_still_second r).strong hx.ad (a := fun i => (X i).c 1)
    (fun i j hj => ((hx.test i).low j hj).2) F hF
  simpa only [still, Glint.witt_self, RingHom.id_apply] using! str

lemma single (hx : X.Valid z K) : X.single.Valid where
  analytic _ _ := Glint.paint_analytic _
  unit := hx.unit
  source w _ _ _ h := hx.source w h
  target j _ _ h := hx.target j h

lemma multi (hx : X.Valid z K) : X.multi.Valid z X.single where
  analytic := X.analytic
  high := X.high
  one := X.hue_one
  unit h := Strong.smul hx.coeff (hx.unit h)
  source w _ _ h u hu := by
    intro _ _ F hF
    simpa only [Glint.turn_zero] using (hx.model w h u hu F hF).symm

end Valid
end FamilyW

def away (r : Run) : Single r true where
  U _ := 1
  band _ j _ := (Paint.ofO _ _).mapMatrix (r.P.second.power j)

lemma away_valid (ha : r.P.AwayInput) : (away r).Valid where
  analytic := by intros i j _ _ _ _ _ _; exact .const _
  unit _ := by
    intro _ _ F _
    change IsUnit (F.mapMatrix 1) ∧ IsUnit (F.mapMatrix 1)ᵀ
    simp
  source _ _ _ _ h := by
    intro _ _ _ _
    congr 1
    rw [show (away r).U (still r) = 1 from rfl, mul_one]
    refine tick_ext fun i => ?_
    rw [map_mul, tick_proj, Run.sailDye, tick_coeffDye]
    change (Paint.ofO _ _).mapMatrix (r.P.second.power _) = _
    rw [← ha _ _ (h.sails i), map_mul, map_proj]
  target _ y _ _ := by
    rw [show (away r).U y = 1 from rfl, mul_one]
    intro _ _ _ _
    rfl

public theorem projects (r : Run) (h : PeriodInput r.P) : Projects r := by
  intro z hd hf
  have solve (b : Bool) (ad : (r.P.sheet b).ell = r.P.p)
      (hb : r.P.HasWPeriods (r.P.sheet b)) :
      ∃ p : Single r b, p.Valid ∧ ∃ m : Multi r b, m.Valid z p := by
    obtain ⟨K, _, hk⟩ := hb z _ r.P.ram_pos hd hf
    choose X hx using fun i => hk (r.height i b)
    have v : FamilyW.Valid X z K := ⟨ad, hx⟩
    exact ⟨_, v.single, _, v.multi⟩
  obtain ⟨p, hp, m, hm⟩ := solve false r.P.first_ell h.first
  obtain ⟨q, hq⟩ : ∃ q : Single r true, q.Valid := by
    by_cases he : r.P.second.ell = r.P.p
    · obtain ⟨q, hq, _⟩ := solve true he (h.second he)
      exact ⟨q, hq⟩
    exact ⟨_, away_valid (h.away he)⟩
  exact ⟨⟨Bool.rec p q, m⟩, (by rintro (_|_); exact hp; exact hq), hm⟩

end Project
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
