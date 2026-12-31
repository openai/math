module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Screen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI

/-!
# Exactness on low cuts

By inner-horizon depth domination and compact excess. Fixed cuts (more
generally varying within compact sets) specialize exactly on both pages.
Even at the thin normalization of *deep* lenses the errors tend to zero.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

def high (t : Row) : ℝ := t.1.2
def offset (t : Row) : ℝ := high t - logPrime t.2

variable (B : Box d.L)

theorem samples_offset :
    ∀ᶠ t in d.samples B, offset t ∈ Icc B.band.lo B.band.hi := by
  filter_upwards [d.samples_lens B] with t h
  have h₁ := ((FBand.le_iff ..).mp h.band).1
  have h₂ := le_trans (le_of_lt (shifted ..).lt) ((FBand.le_iff ..).mp h.band).2
  rw [shifted, FBand.shift_lo, d.probe.lo_high, Int.cast_neg, Int.cast_one,
    neg_one_mul, ← sub_eq_add_neg] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem deep_depth (t : Row) :
    (d.deep B).depth t =
    (B.age - (d.q.high t.1).age) * Real.exp (offset t) * logPrime t.2 := by
  change _ * Probe.scale _ * weightP _ = _
  rw [weightP_eq, Probe.scale, offset, sub_eq_add_neg (high t), Real.exp_add]
  simp only [mul_assoc,high]

/-- Log-prime dominates functions of the probe reference width. -/
theorem samples_large (f : ℝ → ℝ) :
    ∀ᶠ t in d.samples B, f (d.factor t.1) ≤ logPrime t.2 := by
  have h : ∀ᶠ i in d.q.flt, f (d.factor i) + B.band.hi ≤ i.2 := by
    apply d.probe.eventually
    refine .of_forall fun k => ?_
    simp only [factor, Probe.mass_eq]
    exact tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [d.samples_offset B,(d.samples_tendsto B).eventually h] with t ht g
  exact le_of_add_le_add_right (g.trans (sub_le_iff_le_add'.mp ht.2))

theorem deep_large (f : ℝ → ℝ) :
    ∀ᶠ t in d.samples B, f (d.factor t.1) ≤ (d.deep B).depth t := by
  let c := B.age / 2 * Real.exp B.band.lo
  have pos : 0 < c := mul_pos (half_pos B.pos) (Real.exp_pos _)
  filter_upwards [d.samples_offset B,d.samples_large B (fun x => f x / c),
    (d.samples_tendsto B).eventually (d.probe.age.eventually
      (ge_mem_nhds (half_pos B.pos)))] with t ht hlarge hage
  rw [d.deep_depth]
  refine ((div_le_iff₀' pos).mp hlarge).trans
    (mul_le_mul_of_nonneg_right ?_ (logPrime_pos _).le)
  exact mul_le_mul (by linarith only [hage]) (Real.exp_le_exp.mpr ht.1)
    (Real.exp_pos _).le (by linarith only [hage,B.pos])


/-- Samples range over a compact set. -/
def Low {M : Type*} [TopologicalSpace M] (x : Row → M) : Prop :=
  ∃ K, IsCompact K ∧ ∀ᶠ t in d.samples B, x t ∈ K

section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem low_const (x : M) : d.Low B (fun _ => x) :=
  ⟨{x}, isCompact_singleton, .of_forall fun _ => rfl⟩

theorem low_offset : d.Low B offset :=
  ⟨_, isCompact_Icc, d.samples_offset B⟩

variable {d B} {x : Row → M}

theorem Low.prod {y : Row → N} (hx : d.Low B x) (hy : d.Low B y) :
    d.Low B (fun t => (x t,y t)) := by
  obtain ⟨K,hK,hx⟩ := hx
  obtain ⟨S,hS,hy⟩ := hy
  exact ⟨_, hK.prod hS, hx.and hy⟩

theorem Low.map (hx : d.Low B x) {f : M → N} (hf : Continuous f) :
    d.Low B (fun t => f (x t)) := by
  obtain ⟨K,hK,hx⟩ := hx
  exact ⟨_, hK.image hf, hx.mono fun _ h => mem_image_of_mem _ h⟩

end

namespace Page

variable {d} (J : d.Page)

theorem depth_large (f : ℝ → ℝ) :
    ∀ᶠ t in J.samples, f (d.factor t.1) ≤ J.depth t := by
  cases J with
  | deep => exact d.deep_large ..
  | thin B =>
    exact (d.deep_large B (fun x => f x / x)).mono fun _ h =>
      (div_le_iff₀' (d.factor_pos _)).mp h

variable {A C : d.R.Bundle} (f : Mor A.obj C.obj)
  {x : Row → A.Cut} {y : Row → C.Cut}

def error (x : Row → A.Cut) (y : Row → C.Cut) (t : Row) :=
  (d.P.spec t.2).excessMap 0 (J.depth t) A C f (x t) (y t)

theorem low_error (hx : d.Low J.slot x) (hy : d.Low J.slot y) :
    ∀ᶠ t in J.samples, J.error f x y t ≤ J.depth t * (d.factor t.1 * d.factor t.1) := by
  obtain ⟨K,hK,hxy⟩ := hx.prod hy
  choose! D hD using fun (a : ℝ) ha => excessMap_wide f hK (mul_pos ha ha : 0 < a*a)
  filter_upwards [hxy,J.depth_large D,J.depth_pos] with t ht hd hp
  have e := hD _ (d.factor_pos t.1) (d.P.spec t.2) 0 (J.depth t)
  rw [d.weight, one_mul, width, sub_zero, max_eq_left hp.le] at e
  exact e hd _ _ ht


theorem low_mass_error (hx : d.Low J.slot x) (hy : d.Low J.slot y) :
    J.Mass (J.error f x y) 0 := by
  have m := J.depth_mass.mul (d.factor_small.mul d.factor_small)
  rw [mul_zero,mul_zero] at m
  exact J.mass_zero.squeeze m ((J.low_error f hx hy).mono fun _ h =>
    ⟨Specialization.excessMap_nonneg ..,h⟩)

variable {B}

theorem low_beta_error (hx : d.Low B x) (hy : d.Low B y) :
    (d.thin B).Mass ((d.deep B).error f x y) 0 := by
  have m := (d.thin B).depth_mass.mul d.factor_small
  rw [mul_zero] at m
  refine (d.thin B).mass_zero.squeeze m ?_
  refine ((d.deep B).low_error f hx hy).mono fun t h => ⟨Specialization.excessMap_nonneg ..,?_⟩
  rwa [d.depth_compare, mul_comm (d.factor _), mul_assoc]


theorem error_aid (x z : Row → A.Cut) (t : Row) :
    J.error (aid _) x z t =
    gap (J.sp A t (x t) ⊓ J.sp A t (z t)) (J.sp A t (x t ⊓ z t)) := by
  rw [gap, inf_eq_right.mpr (le_inf (Specialization.sp_mono _ _ _ _ inf_le_left)
    (Specialization.sp_mono _ _ _ _ inf_le_right)), Specialization.rk_sp, d.weight, one_mul,
    error, Specialization.excessMap_aid, Specialization.excess, Place.len, d.weight, div_one]
  rfl

theorem error_bot (x : Row → A.Cut) (t : Row) :
    J.error f x ⊥ t =
    gap (J.sp C t ((A.map C f).push (x t))) (((J.red t).map f).push (J.sp A t (x t))) := by
  rw [gap, inf_eq_right.mpr (Specialization.push_sp_le _ _ _ _ _ f le_rfl),
    Specialization.rk_sp, d.weight, one_mul, error, Specialization.excessMap_eq,
    Pi.bot_apply, Specialization.sp_bot, sup_bot_eq, sup_bot_eq, Place.len, d.weight, div_one]
  rfl


theorem exact_of_low {z : Row → A.Cut} (hx : d.Low J.slot x) (hz : d.Low J.slot z) :
    J.Exact A x z := by
  refine le_antisymm (le_inf (J.print_mono A inf_le_left) (J.print_mono A inf_le_right)) ?_
  rw [← gap_eq_zero,print,print,print,← hit_inf]
  exact (mass_hit_gap ..).unique
    ((J.low_mass_error (aid _) hx hz).congr (.of_forall fun t => J.error_aid _ _ t))

theorem print_push (hx : d.Low J.slot x) :
    J.print C (fun t => (A.map C f).push (x t)) =
    J.hit (fun t => ((J.red t).map f).push (J.sp A t (x t))) := by
  refine le_antisymm ?_ (hit_le_hit _ _ (.of_forall fun _ =>
    Specialization.push_sp_le _ _ _ _ _ f le_rfl))
  rw [← gap_eq_zero,print]
  exact (mass_hit_gap ..).unique
    ((J.low_mass_error f hx (d.low_const _ ⊥)).congr (.of_forall fun t => J.error_bot _ _ t))

@[simp] theorem fixed_inf (x y : A.Cut) :
    J.fixed A (x ⊓ y) = J.fixed A x ⊓ J.fixed A y :=
  J.exact_of_low (d.low_const _ x) (d.low_const _ y)

@[simp] theorem fixed_sup (x y : A.Cut) :
    J.fixed A (x ⊔ y) = J.fixed A x ⊔ J.fixed A y :=
  (J.exact_of_low (d.low_const _ x) (d.low_const _ y)).sup

end Page
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
