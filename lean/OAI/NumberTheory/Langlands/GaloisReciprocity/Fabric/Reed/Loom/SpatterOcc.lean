module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Spatter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Measurable tests for slot occupation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Filter _root_.MeasureTheory

variable {E : Set c.sky.Z}

def patch (X : Shape c.sky) (h : MeasurableSet E) : Shape c.sky :=
  ⟨.low, X.thick.restrict h⟩

omit [Kit] [B.Valid] [House T] [c.Valid] in
theorem mass_patch (h : MeasurableSet E) :
    (patch X h).mass = ∫ z in E, X.thick z ∂c.sky.κ :=
  X.thick.mass_restrict h

omit [Kit] [B.Valid] [House T] [c.Valid] in
theorem mask_patch (X : Shape c.sky) (h : MeasurableSet E) :
    (patch X h).Mask X :=
  Eventually.of_forall fun z => by
    by_cases hz : z ∈ E <;> simp [patch,hz]

theorem occ_patch (x : L.Cut X i) (h : MeasurableSet E) :
    L.base.occ ((L.base.res (mask_patch X h)).cut x) =ᵐ[c.sky.κ]
      ((L.base.occ x).restrict h : Profile _) := by
  let y := (L.base.crop (mask_patch X h).starts).cut x
  filter_upwards [L.law.occ_le y,L.law.occ_crop (mask_patch X h).starts x] with z b e
  by_cases hz : z ∈ E
  · rw [Profile.coe_restrict, Set.indicator_of_mem hz]
    exact e (by simp [patch,hz])
  · rw [Profile.coe_restrict, Set.indicator_of_notMem hz]
    exact le_antisymm (b.trans (by simp [patch,hz])) ((L.base.occ y).nonneg z)

theorem integral_patch (x : L.Cut X i) (h : MeasurableSet E) :
    ∫ z in E, L.base.occ x z ∂c.sky.κ =
      (patch X h).mass * rk ((L.base.res (mask_patch X h)).cut x) := by
  change _ = L.base.len _
  rw [L.law.len_eq, Side.mass_congr _ (L.occ_patch x h)]
  exact (Profile.mass_restrict _ h).symm

theorem res_spatter (m : Y.Mask X) (x : Spot c b i) :
    (L.base.res m).cut (L.spatter X x) = L.spatter Y x :=
  L.crop_spatter m.starts x

theorem occ_spatter (X : Shape c.sky) (x : Spot c b i) :
    L.base.occ (L.spatter X x) =ᵐ[c.sky.κ] (fun z => rk x * X.thick z) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L.base.occ _).integrable
    (X.thick.integrable.const_mul _) (fun E h _ => ?_)
  rw [L.integral_patch _ h, res_spatter, rk_spatter, integral_const_mul,
    ← mass_patch h, ← mul_assoc, L.law.mul_slot_rank, mul_comm]

theorem occ_mix {k : Alphabet} {p : Port i k} {q : Port j k} (h : p.Apart q)
    (x : L.Cut X i) (d : Spot c b j) :
    L.base.occ ((L.base.slot X).push p x ⊓ (L.base.slot X).push q (L.spatter X d)) =ᵐ[c.sky.κ]
      (fun z => L.base.occ x z * rk d) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L.base.occ _).integrable
    ((L.base.occ x).integrable.mul_const _) (fun E he _ => ?_)
  rw [L.integral_patch _ he, integral_mul_const, L.integral_patch _ he,
    (L.law.res_exact _).inf, Beam.cut_push, Beam.cut_push, res_spatter,
    inf_comm, L.rk_mix h.symm]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
