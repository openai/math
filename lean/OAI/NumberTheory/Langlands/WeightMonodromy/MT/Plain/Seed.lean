module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.RayAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample.Slot
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide

import OAI.NumberTheory.Langlands.EN.GeoBasic
public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic

/-!
# Ordinary windows from rays

At a sample, additive carry discrepancies are small. Even at depth
zero we get a positive margin of precision for the lift of this
particular sample, enough for the cooling argument.

We get a window valid up to that margin with the expected order.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open ArithmeticGeometry.Langlands

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


public lemma norm_budget {x : Whole p} (h : Ball.proj p n x = 0) :
    ‖x‖ ≤ Real.exp (-depthBudget p n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  simpa [Deep,pRad,Real.rpow_def_of_pos hp,depthBudget,mul_comm] using Ball.deep h

public lemma margin_exists {X : Type*} [Finite X] (z : X → Whole p)
    (h : ∀ x, Ball.proj p n (z x) = 0) :
    ∃ d, depthBudget p n ≤ d ∧ 0 < d ∧ ∀ x, ‖z x‖ ≤ Real.exp (-d) := by
  open Topology in
  have k : ∀ᶠ d : ℝ in 𝓝 0, ∀ x, ‖z x‖ < Real.exp (-d) := by
    refine eventually_all.mpr fun x => ?_
    refine (isOpen_lt continuous_const (Real.continuous_exp.comp continuous_neg)).mem_nhds ?_
    simpa using Ball.norm_lt (h x)
  obtain ⟨a,b,h0,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp k
  obtain ⟨c,hc,hcb⟩ := exists_between h0.2
  have w := e (show c ∈ Set.Ioo a b from ⟨h0.1.trans hc,hcb⟩)
  rcases le_total c (depthBudget p n) with l|l
  · exact ⟨_,le_rfl,hc.trans_le l, fun x => norm_budget (h x)⟩
  · exact ⟨_,l,hc,fun x => (w x).le⟩

variable (A : Sample p n)

private lemma carry_exists :
    ∃ d, depthBudget p n ≤ d ∧ 0 < d ∧
      ∀ x : A × A, ‖A.lift (x.1+x.2) - A.lift x.1 - A.lift x.2‖ ≤ Real.exp (-d) :=
  margin_exists _ fun _ => by rw [map_sub,map_sub,A.proj_lift,A.proj_lift,A.proj_lift,map_add,
    add_sub_cancel_left,sub_self]

public def margin := (carry_exists A).choose

public def window (C : Input T G) (A : Sample p n) (f : Image) : Em G (labOf A) :=
  Classical.epsilon fun x => x.state =
    C.ray (labOf A).lab 0 f (fun _ a => A.lift a)

@[expose] public section

lemma le_margin : depthBudget p n ≤ margin A := (carry_exists A).choose_spec.1
lemma margin_pos : 0 < margin A := (carry_exists A).choose_spec.2.1
lemma carry (x y : A) :
    ‖A.lift (x+y) - A.lift x - A.lift y‖ ≤ Real.exp (-margin A) :=
  (carry_exists A).choose_spec.2.2 (x,y)

abbrev Fit := Fits .base A.width (margin A)

lemma fit_zero : Fit A 0 := fits_zero (margin_pos A).le

variable {A}

lemma fit (hf : OFit .base A f) : Fit A f := hf.mono le_rfl (le_margin A)

/-- Emitter at a fresh slot. -/
lemma exists_slot [Control G] [Split G] [InputAPI] [RayAPI]
    (C : Input T G) (r : T.Rated)
    (L : AL) {q y} (hy : T.Slot q y)
    {I} (hn : Narrow (Real.log q) I) (hf : Mask f I)
    {d} (hd : EnergyLE f d)
    (e : ∀ t, ∀ a b : L, ‖y t (a+b) - y t a - y t b‖ ≤ Real.exp (-d)) :
    ∃ x : Em G L, x.state = C.ray L.lab 0 f y := by
  have ray := RayAPI.sensor r C
  obtain ⟨b,hb,h⟩ := hf.bound
  have ceil := ray.ceiling L hy hn hf hd (.const b) (.of_forall fun _ => hb) h e
  rw [← shade_lens C L (.const b),(makeBank C).shade_const] at ceil
  refine ⟨⟨_,⟨0,b,hb,?_,ceil⟩,?_⟩,rfl⟩
  · exact ray.low L.lab hy hn hf L ⟨id,True.intro⟩
  · have w := ray.braid L.lab L id hy hy hn hn hf hf hd le_rfl 1 (by simp)
      (fun t _ _ => by simpa using e t _ _) le_rfl (.of_forall fun _ => by simp)
    rwa [warm_zero] at w

variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r

lemma state (hf : Fit A f) :
    (window C A f).state = C.ray (labOf A).lab 0 f (fun _ x => A.lift x) := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  exact Classical.epsilon_spec (exists_slot C r (labOf A) (A.slot r) hn
    ⟨hf.toFrame,hb⟩ (hf.energy rfl) (fun _ => carry A))

lemma nonneg (hf : Fit A f) :
    Em.c G _ 0 ≤ window C A f := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  rw [Em.le_def,state C r hf]
  exact (RayAPI.sensor r C).low _ (A.slot r) hn ⟨hf.toFrame,hb⟩
    (labOf A) ⟨id,True.intro⟩

lemma le_shade (hf : Fit A f) {q} (hq : IsTap q)
    (hq0 : ∀ᵐ a ∂ω, 0 ≤ q a) (h : ∀ᵐ x ∂rays, f x ≤ q x.1) :
    window C A f ≤ (makeBank C).shade (labOf A) q := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  erw [Em.le_def,state C r hf, shade_lens _ _ hq]
  exact (RayAPI.sensor r C).ceiling _ (A.slot r) hn ⟨hf.toFrame,hb⟩
    (hf.energy rfl) hq hq0 h (fun _ => carry A)

lemma mono_warm (hf : Fit A f) (hg : Fit A g)
    {I} (hn : Narrow A.width I) (hb : InBand f I) (hb' : InBand g I)
    {s} (hs : 0 ≤ s) (h : ∀ᵐ x ∂rays, f x ≤ g x + s) :
    window C A f ≤ (window C A g).translate s := by
  rw [Em.le_def,state C r hf, Em.state_translate,state C r hg]
  exact (RayAPI.sensor r C).braid (labOf A).lab (labOf A) id (A.slot r) (A.slot r) hn hn
    ⟨hf.toFrame,hb⟩ ⟨hg.toFrame,hb'⟩ (hf.energy rfl)
    le_rfl 1 (by simp) (fun _ x a => by rw [one_mul]; exact carry A a x) hs (by simpa)

lemma mono (hf : Fit A f) (hg : Fit A g) (h : f ≤ᵐ[rays] g) :
    window C A f ≤ window C A g := by
  obtain ⟨_,hn,hb⟩ := hg.narrow
  simpa using mono_warm C r hf hg hn (hb.weaken hf.nonneg h) hb le_rfl (by simpa)

lemma congr (hf : Fit A f) (h : f =ᵐ[rays] g) :
    window C A f = window C A g :=
  le_antisymm (mono C r hf (hf.congr h) h.le) (mono C r (hf.congr h) hf h.symm.le)

lemma zero (A : Sample p n) : window C A 0 = Em.c G _ 0 := by
  apply le_antisymm _ (nonneg C r (fit_zero A))
  exact (le_shade C r (fit_zero A) (.const 0) (.of_forall fun _ => le_rfl)
    (.of_forall fun _ => le_rfl)).trans_eq ((makeBank C).shade_const _ 0)

lemma sees (X : L) {q} {y} (hy : T.Slot q y)
    (hf : Fit A f) (hn : ∃ I, Narrow (Real.log q) I ∧ Mask f I)
    {d} (hd : EnergyLE f d) (v : X → A)
    (h : ∀ t x, ‖y t x - A.lift (v x)‖ ≤ Real.exp (-d)) :
    Sees (window C A f) (C.ray X 0 f y) v := by
  obtain ⟨I,hi,hm⟩ := hn
  obtain ⟨J,hj,hb⟩ := hf.narrow
  have e : EnergyLE f (min (margin A) d) :=
    ((hf.energy rfl).and hd).mono fun _ k => le_min k.1 k.2
  replace hm : Mask f (I ∩ J) := ⟨hm.toFrame,hm.band.inter hb⟩
  unfold Sees
  rw [state C r hf, ← warm_zero (C.ray ..)]
  refine (RayAPI.sensor r C).braid X (labOf A) v hy (A.slot r)
    (hi.subset Set.inter_subset_left) (hj.subset Set.inter_subset_right)
    hm hm e le_rfl 1 (by simp) ?_ le_rfl (.of_forall fun _ => by simp)
  intro t x a
  rw [one_mul,← sub_sub_sub_cancel_right _ (y t x) (A.lift (v x))]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (carry A a _).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left ..)))
  · rw [norm_neg]
    exact (h t x).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right ..)))

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

