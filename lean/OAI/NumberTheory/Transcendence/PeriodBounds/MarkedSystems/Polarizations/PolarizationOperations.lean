module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Seed
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.LimitCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
open scoped Kronecker

class PolarizationLaws : Prop where
  tensor {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {m : Type} [DecidableEq m] [Fintype m] {X : HodgeSystem p H n} {Y : HodgeSystem p H m} :
    X.Horizontal → Y.Horizontal → (X.tensor Y).Horizontal
  dual {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : HodgeSystem p H n} :
    X.Horizontal → X.dual.Horizontal
  span {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : HodgeSystem p H n} :
    X.Horizontal → ∃ L : ℕ, (∀ x, (X.fiber x).F (-L) = ⊤) ∧ ∀ x, (X.fiber x).F (L+1) = ⊥
  vertical {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {C : Cage H} (T : C.TangentialMarking) {V : HodgeSystem p C.W n} {w : ℤ} (h : V.IntegralVariation w)
    (x : H.Mark) :
    ∃ B r, IsPolarizedPeriodDisk B w (T.monC V) r (T.flag V x)
  tune {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {C : Cage H} (T : C.TangentialMarking) {V : HodgeSystem p C.W n} {w : ℤ} (h : V.IntegralVariation w) :
    IsNilpotent (T.monC V - 1) → ∃ U, T.Tuning w V U

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
  {m : Type} [DecidableEq m] [Fintype m] {w k : ℤ}

namespace HodgeSystem

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m}

lemma dual_twice (X : HodgeSystem p H n) : X.dual.dual = X := by
  refine HodgeSystem.ext (ArithmeticSystem.ext ?_ ?_) ?_
  · funext x y r; simp
  · funext x y e; simp
  · funext x; rw [dual_fiber, dual_fiber, MHS.dual_dual]

variable {B : Mat m}

lemma Glow.sub (h : Y.Glow w B) (f : X.Map Y) (i : f.Mono) :
    let b := f.β.map (algebraMap ℚ ℂ)
    X.Glow w (bᵀ * B * b) where
  fiber x := by
    have hx := h.fiber x
    have m := MHS.sys_isHom.mpr (f.morph x)
    exact ⟨(X.fiber x).sys_hasMHS.isMHS, hx.pure.of_mono m (i.map _),
      hx.polar.pullback m (i.map _)⟩
  isom x y e := by
    dsimp only
    have c := congrArg (·.map (algebraMap ℚ ℂ)) (f.shift_intertwines x y e)
    rw [Matrix.map_mul, Matrix.map_mul] at c
    rw [← (f.morph x).rat.conjTranspose_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← conjTranspose_mul, ← c, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← c, ← Matrix.mul_assoc B, ← Matrix.mul_assoc _ (B * _),
      ← Matrix.mul_assoc _ B, h.isom x y e]

lemma Glow.quotient (h : Y.Glow w B) (f : Y.Map X) (i : f.Epi) :
    ∃ A, X.Glow w A := by
  have s := (h.dual.sub f.dual (Map.mono_dual.mpr i)).dual
  rw [dual_twice, neg_neg] at s
  exact ⟨_, s⟩

variable [PolarizationLaws]

lemma Glow.toPolar (h : Y.Glow w B) (v : Y.Horizontal) :
    ∃ P : Pairing m, P.Q = Complex.I ^ (-w) • B ∧ Y.Polar w P := by
  obtain ⟨L, lo, hi⟩ := PolarizationLaws.span v
  obtain ⟨P, -, q, p⟩ := h.exists_polar L lo hi
  exact ⟨P, q, p⟩

lemma Glow.waltz (h : Y.Glow w B) (v : Y.Horizontal)
    (i : Y.Integral) (j : Y.BettiIntegral) : Y.IntegralVariation w := by
  obtain ⟨P, -, p⟩ := h.toPolar v
  exact ⟨i, j, v, P, p⟩

lemma IntegralVariation.dual (h : X.IntegralVariation w) : X.dual.IntegralVariation (-w) := by
  obtain ⟨_, p⟩ := h.polar
  exact p.glow.dual.waltz (PolarizationLaws.dual h.horizontal)
    (Tool.dual.integral h.integral h.integral)
    (Tool.dual.betti h.bettiIntegral h.bettiIntegral)

lemma IntegralVariation.tensor (h : X.IntegralVariation w) (g : Y.IntegralVariation k) :
    (X.tensor Y).IntegralVariation (w+k) := by
  obtain ⟨_, p⟩ := h.polar
  obtain ⟨_, b⟩ := g.polar
  exact (p.glow.tensor b.glow).waltz (PolarizationLaws.tensor h.horizontal g.horizontal)
    (Tool.tensor.integral h.integral g.integral)
    (Tool.tensor.betti h.bettiIntegral g.bettiIntegral)

end HodgeSystem

/-! ## Tuning operations -/

namespace Cage.TangentialMarking

variable {C : Cage H} (T : C.TangentialMarking)

lemma mon_dual (V : ArithmeticSystem p C.W n) : T.mon V.dual = glDual (T.mon V) := rfl

lemma mon_tensor (V : ArithmeticSystem p C.W n) (W : ArithmeticSystem p C.W m) :
    T.mon (V.tensor W) = glTens (T.mon V, T.mon W) := rfl

lemma monC_dual (V : HodgeSystem p C.W n) :
    T.monC V.dual =
      (glDual (GeneralLinearGroup.map (algebraMap ℚ ℂ) (T.mon V.toArithmeticSystem))).val := by
  rw [← map_glDual, ← mon_dual, monC, HodgeSystem.dual_toArithmeticSystem]
  rfl

lemma monC_tensor (V : HodgeSystem p C.W n) (W : HodgeSystem p C.W m) :
    T.monC (V.tensor W) = T.monC V ⊗ₖ T.monC W := by
  change (GeneralLinearGroup.map _ _).val = _
  rw [HodgeSystem.tensor_toArithmeticSystem, mon_tensor, map_glTens]
  rfl

variable {T} {V : HodgeSystem p C.W n} {W : HodgeSystem p C.W m}
  {U : HodgeSystem p H n} {Z : HodgeSystem p H m}

lemma Tuning.nil (h : T.Tuning w V U) : IsNilpotent (T.monC V - 1) :=
  (h.limit H.zero).unip

lemma mon_step (T : C.TangentialMarking) (f : V.Map W) :
    f.β * (T.mon V.toArithmeticSystem).val = (T.mon W.toArithmeticSystem).val * f.β :=
  (f.shift_intertwines ..).symm

lemma monC_step (T : C.TangentialMarking) (f : V.Map W) :
    f.β.map (algebraMap ℚ ℂ) * T.monC V =
      T.monC W * f.β.map (algebraMap ℚ ℂ) := by
  rw [monC, monC, ← Matrix.map_mul, T.mon_step, Matrix.map_mul]

lemma Tuning.morph (h : T.Tuning w V U) (g : T.Tuning w W Z)
    (f : V.Map W) (x : H.Mark) :
    (U.fiber x).IsHom (Z.fiber x) (f.β.map (algebraMap ℚ ℂ)) :=
  (h.limit x).isHom (g.limit x)
    (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩) (T.monC_step f)
    (Filter.Eventually.of_forall fun z => (f.morph (T.atZ x z)).map_F)

lemma nil_epi (f : V.Map W) (e : f.Epi)
    (h : IsNilpotent (T.monC V - 1)) : IsNilpotent (T.monC W - 1) := by
  have eq (j : ℕ) : f.β.map (algebraMap ℚ ℂ) * (T.monC V - 1)^j =
      (T.monC W - 1)^j * f.β.map (algebraMap ℚ ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact msq_mul ih (by rw [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, T.monC_step])
  obtain ⟨j, hj⟩ := h
  exact ⟨j, mat_cancel_right (e.map _) (by rw [← eq, hj, Matrix.mul_zero, Matrix.zero_mul])⟩

variable [PolarizationLaws]

lemma Tuning.dual (h : T.Tuning w V U) : T.Tuning (-w) V.dual U.dual := by
  obtain ⟨Y, g⟩ := PolarizationLaws.tune T h.waltz.dual (by
    rw [monC_dual]; exact SchwarzBounds.Limit.dual_unip h.nil)
  refine ⟨g.waltz, ⟨fun x z hx y z' hy σ e r hp => ?_⟩, fun x => ?_⟩
  · simp only [HodgeSystem.dual_toArithmeticSystem, ArithmeticSystem.dual_tr]
    rw [h.reach.via x z hx y z' hy σ e r hp]
  · have l := g.limit x
    rw [monC_dual] at l ⊢
    rw [HodgeSystem.dual_fiber, SchwarzBounds.Limit.dual_eq (h.limit x) l]
    exact l

lemma Tuning.tensor (h : T.Tuning w V U) (g : T.Tuning k W Z)
    (vertical : PeriodDiskLimitTheory) :
    T.Tuning (w+k) (V.tensor W) (U.tensor Z) := by
  obtain ⟨Y, t⟩ := PolarizationLaws.tune T (h.waltz.tensor g.waltz) (by
    rw [monC_tensor]; exact SchwarzBounds.Limit.tensor_unip h.nil g.nil)
  refine ⟨t.waltz, ⟨fun x z hx y z' hy σ e r hp => ?_⟩, fun x => ?_⟩
  · simp only [HodgeSystem.tensor_toArithmeticSystem, ArithmeticSystem.tensor_tr]
    rw [h.reach.via x z hx y z' hy σ e r hp, g.reach.via x z hx y z' hy σ e r hp]
  · obtain ⟨_, _, v⟩ := PolarizationLaws.vertical T h.waltz x
    obtain ⟨_, _, u⟩ := PolarizationLaws.vertical T g.waltz x
    have l := t.limit x
    rw [monC_tensor] at l ⊢
    rw [HodgeSystem.tensor_fiber, SchwarzBounds.Limit.tensor_eq vertical v u (h.limit x) (g.limit x) l]
    exact l

end Cage.TangentialMarking

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
