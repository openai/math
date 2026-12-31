module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.AggForms
public import OAI.NumberTheory.Langlands.LMS.Subsystem
public import OAI.NumberTheory.Langlands.LMS.Convolution

/-! # From disintegration to thermal models -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

open MeasureTheory
variable [SheetAPI] [ForkAPI] [ClearAPI] [RecoveryAPI.{0}]

def image (T : Thermal K) (A : Row Wires) (f : (a : T.Scenario) → localSys a A) : Prop :=
  ∃ x : T.charts A, localPt x = f

lemma inputs (T : Thermal K) : LMS.AggregateInputs T.samples localSys T.image where
  zero A := ⟨T.charts.origin A, funext (fun a => a.recovers.map_origin A)⟩
  shift := by
    rintro _ _ ⟨x,rfl⟩ t
    exact ⟨T.charts.shift x t, funext (fun a => a.recovers.map_shift x t)⟩
  act := by
    rintro _ _ e _ ⟨x,rfl⟩
    exact ⟨T.charts.act e x, funext (fun a => a.recovers.map_act e x)⟩
  sum := by
    rintro _ _ h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨T.charts.sum h x y, funext (fun a => a.recovers.map_sum h x y)⟩
  mul := by
    rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨T.charts.mul x y, funext (fun a => a.recovers.map_mul x y)⟩
  integrable_dist_sq := by
    rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact int_Dsq x y

structure Grouping (T : Thermal K) where
  S : LMS Wires
  d : S.Disintegration T.samples localSys
  full {A : Row Wires} (x : T.charts A) : d.Represents (localPt x)

namespace Grouping
variable (g : Grouping T)

def map (x : T.charts A) : g.S A := g.d.lift (localPt x)
lemma rel (x : T.charts A) : g.d.Rel (g.map x) (localPt x) := (g.full x).rel_lift

lemma map_origin (A : Row Wires) : g.map (T.charts.origin A) = 0 :=
  ((g.rel _).eq_iff (g.d.rel_zero A)).mpr
    (Eventually.of_forall (fun a => a.recovers.map_origin A))

lemma map_act (e : A.Iso B) (x : T.charts A) :
    g.map (T.charts.act e x) = g.S.act e (g.map x) :=
  ((g.rel _).eq_iff ((g.rel x).act e)).mpr
    (Eventually.of_forall (fun a => a.recovers.map_act e x))

lemma map_shift (x : T.charts A) (t : ℝ) : g.map (T.charts.shift x t) = shift (g.map x) t :=
  ((g.rel _).eq_iff ((g.rel x).shift t)).mpr
    (Eventually.of_forall (fun a => a.recovers.map_shift x t))

lemma map_sum (h : A.Same B) (x : T.charts A) (y : T.charts B) :
    g.map (T.charts.sum h x y) = g.S.sum h (g.map x) (g.map y) :=
  ((g.rel _).eq_iff ((g.rel x).sum (g.rel y) h)).mpr
    (Eventually.of_forall (fun a => a.recovers.map_sum h x y))

lemma map_mul (x : T.charts A) (y : T.charts B) :
    g.map (T.charts.mul x y) = g.S.mul (g.map x) (g.map y) :=
  ((g.rel _).eq_iff ((g.rel x).mul (g.rel y))).mpr
    (Eventually.of_forall (fun a => a.recovers.map_mul x y))

lemma Dsq_map (x y : T.charts A) :
    (∫ a, Dsq x y a ∂T.samples) = dist (g.map x) (g.map y) ^ 2 :=
  (g.rel x).integral_dist_sq (g.rel y)

lemma avg_map (x y : T.charts A) : avg x y = rk (g.map x) - rk (g.map y) := by
  let z := T.charts.shift x 1
  have i : Integrable (fun a => Dsq z y a - Dsq x y a) T.samples :=
    (int_Dsq z y).sub (int_Dsq x y)
  rw [rank_dist, ←g.map_shift, avg, funext (dm_eq x y), integral_div,
    integral_sub i (integrable_const _),
    integral_sub (int_Dsq z y) (int_Dsq x y), integral_const, g.Dsq_map, g.Dsq_map]
  simp [z]

lemma pure (conv : LMS.ConvolutionAPI.{0}) (hs : T.Single) : g.S.Pure := by
  have : Subsingleton T.Scenario := by
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := omega.cls_surjective a
    obtain ⟨y,rfl⟩ := omega.cls_surjective b
    exact congrArg _ (funext (fun i => (hs i).elim _ _))
  obtain ⟨a⟩ := T.samples.nonempty_of_neZero
  have at_a {p : T.Scenario → Prop} (hp : ∀ᵐ b ∂T.samples, p b) : p a := by
    obtain ⟨b,h⟩ := hp.exists
    exact Subsingleton.elim b a ▸ h
  have ds {A : Row Wires} (x y : g.S A) : dist x y ^ 2 = dist (g.d.rep x a) (g.d.rep y a) ^ 2 := by
    rw [←g.d.integral_dist_sq]
    let h b := dist (g.d.rep x b) (g.d.rep y b) ^ 2
    change (∫ b, h b ∂T.samples) = h a
    rw [funext (fun b => congrArg h (Subsingleton.elim b a))]
    simp
  have : (localSys a).Pure := (conv _).mp a.recovers.convolution
  constructor
  intro A x hx
  have r : rk (g.d.rep x a) = 0 := by
    have h := rank_dist x 0
    rw [hx,g.S.rk_zero,ds,ds x,at_a (g.d.rep_shift _ _),at_a (g.d.rep_zero _),
      ←rank_dist,(localSys a).rk_zero,sub_zero,sub_zero] at h
    exact h.symm
  unfold LMS.Centered
  rw [ds,ds x,at_a (g.d.rep_mul x x),at_a (g.d.rep_zero _),at_a (g.d.rep_zero _)]
  exact LMS.Pure.centered _ r

def core := g.S.span (fun y => ∃ x, g.map x = y)

def chart (x : T.Raw A) : T.charts A := if h : x.Good then ⟨x,h⟩ else T.charts.origin A

def pt (x : T.Raw A) : g.core.system A :=
  ⟨g.map (chart x), LMS.span_has (P := fun y => ∃ z, g.map z = y) ⟨_,rfl⟩⟩

lemma pt_val {x : T.Raw A} (hx : x.Good) : (g.pt x).1 = g.map ⟨x,hx⟩ := by
  change g.map (chart x) = _
  erw [chart,dite_eq_left hx]

lemma gen :
    g.core.system.Generates (fun {A} y => ∃ x : T.Raw A, x.Good ∧ g.pt x = y) := by
  intro U hu
  apply LMS.span_generates (fun y => ∃ z, g.map z = y) U
  rintro _ y ⟨x,h⟩
  apply hu
  refine ⟨x.1,x.2,Subtype.ext ?_⟩
  exact (g.pt_val x.2).trans h

lemma dist_pt {x y : T.Raw A} (hx : x.Good) (hy : y.Good) :
    dist (g.pt x) (g.pt y) ^ 2 =
      ∫ a, Dsq (T := T) ⟨x,hx⟩ ⟨y,hy⟩ a ∂T.samples := by
  change dist (g.pt x).1 (g.pt y).1 ^ 2 = _
  erw [pt_val _ hx,pt_val _ hy,g.Dsq_map]

lemma rk_pt {x y : T.Raw A} (hx : x.Good) (hy : y.Good) :
    rk (g.pt x) - rk (g.pt y) = avg (T := T) ⟨x,hx⟩ ⟨y,hy⟩ := by
  change rk (g.pt x).1 - rk (g.pt y).1 = _
  erw [pt_val _ hx,pt_val _ hy,g.avg_map]

def model (conv : LMS.ConvolutionAPI.{0}) : Model T where
  sys := g.core.system
  pt := g.pt
  generates := g.gen
  pure hs := by
    have := g.pure conv hs
    exact ⟨fun x hx => LMS.Pure.centered x.1 hx⟩
  pt_zero := Subtype.ext ((g.pt_val Ops.good_zero).trans (g.map_origin _))
  pt_shift {_ x} hx t := by
    refine Subtype.ext ?_
    change _ = shift (g.pt x).1 t
    rw [g.pt_val (Ops.good_shift hx t),g.pt_val hx]
    exact g.map_shift ⟨x,hx⟩ t
  pt_act {_ _ x} hx e := by
    refine Subtype.ext ?_
    change _ = g.S.act e (g.pt x).1
    rw [g.pt_val (Ops.good_act hx e),g.pt_val hx]
    exact g.map_act e ⟨x,hx⟩
  pt_sum {_ _ x y} hx hy h := by
    refine Subtype.ext ?_
    change _ = g.S.sum h (g.pt x).1 (g.pt y).1
    rw [g.pt_val (Ops.good_sum ClearAPI.clear hx hy h),g.pt_val hx,g.pt_val hy]
    exact g.map_sum h ⟨x,hx⟩ ⟨y,hy⟩
  pt_mul {_ _ x y} hx hy := by
    refine Subtype.ext ?_
    change _ = g.S.mul (g.pt x).1 (g.pt y).1
    rw [g.pt_val (Ops.good_mul hx hy),g.pt_val hx,g.pt_val hy]
    exact g.map_mul ⟨x,hx⟩ ⟨y,hy⟩
  expansion hx hy := by
    rw [g.dist_pt hx hy,g.rk_pt hx hy]
    exact agg_expansion (T := T) ⟨_,hx⟩ ⟨_,hy⟩
  upper hx hy _ hJ := by
    rw [g.rk_pt hx hy]
    exact agg_upper (T := T) ⟨_,hx⟩ ⟨_,hy⟩ hJ
  lower hx hy _ hJ := by
    rw [g.rk_pt hx hy]
    exact agg_lower (T := T) ⟨_,hx⟩ ⟨_,hy⟩ hJ

end Grouping

lemma model_exists [LMS.HaveAggregation.{0,0}] (conv : LMS.ConvolutionAPI.{0}) (T : Thermal K) :
    Nonempty (Model T) := by
  obtain ⟨S,d,h⟩ := LMS.exists_aggregate.{0,0} (inputs T)
  let g : Grouping T := ⟨S,d,fun x => h ⟨x,rfl⟩⟩
  exact ⟨g.model conv⟩

theorem api_of_recovery [LMS.HaveAggregation.{0,0}] (conv : LMS.ConvolutionAPI.{0}) :
    ThreadAPI where
  rawLaw := raw_law
  model := model_exists conv

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
