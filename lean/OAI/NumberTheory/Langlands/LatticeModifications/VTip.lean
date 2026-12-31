module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
import Mathlib.Tactic.Module

/-!
# Vertically backed tips

A vertical offer family for tropical insertion works throughout an interval
where we can turn relative energies into rank estimates (`Ward`). Here we
state the elementary geometric conditions. We only check the interval on
touches; applications can use rows detecting effectivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG Insertion

variable {R : Roster} {S : Shape R} {O : Layer S}
  (Y : Farm O)

/-- A fee is backed if it is in the working interval and
its remaining polarization is weak. -/
structure InTip (d : VDivR Y.param) (L : EPicR Y.special.gd) (cap : VDivR Y.param) : Prop where
  nonneg (a : Y.param.Touch) : 0 ≤ a.eval d
  bound (a : Y.param.Touch) : a.eval d ≤ a.eval cap
  weak : L - Y.cl d ∈ Y.special.gd.weak

/-- A vertically backed tip. -/
structure VTip (t : Tip (VDivR Y.param)) (κ : ℝ)
    (L : EPicR Y.special.gd) (cap : VDivR Y.param) : Prop where
  nonneg : 0 ≤ κ
  good (a : Y.param.Touch) : (t.map a.eval).Good κ
  apex : Y.InTip t.apex L cap
  shallow : Y.InTip t.shallow L cap
  deep : Y.InTip t.deep L cap

variable {Y} {t : Tip (VDivR Y.param)} {κ δ : ℝ}
  {L L' : EPicR Y.special.gd} {d e cap cap' : VDivR Y.param}

lemma InTip.add (h : Y.InTip d L cap) (k : Y.InTip e L' cap') :
    Y.InTip (d + e) (L + L') (cap + cap') where
  nonneg a := by rw [map_add]; exact add_nonneg (h.nonneg a) (k.nonneg a)
  bound a := by rw [map_add, map_add]; exact add_le_add (h.bound a) (k.bound a)
  weak := by rw [map_add, add_sub_add_comm]; exact add_mem h.weak k.weak

lemma InTip.smul (h : Y.InTip d L cap) {r : ℝ} (hr : 0 ≤ r) :
    Y.InTip (r • d) (r • L) (r • cap) where
  nonneg a := by rw [map_smul]; exact mul_nonneg hr (h.nonneg a)
  bound a := by
    rw [map_smul, map_smul]
    exact mul_le_mul_of_nonneg_left (h.bound a) hr
  weak := by
    rw [map_smul, ← smul_sub]
    exact PointedCone.smul_mem _ hr h.weak

private lemma InTip.mix {f} (hd : Y.InTip d L cap)
    (he : Y.InTip e L cap) (hf : Y.InTip f L cap)
    (hδ : 0 ≤ δ) (hp : 0 ≤ 1 - δ - δ ^ 2) :
    Y.InTip ((1 - δ - δ ^ 2) • d + δ ^ 2 • e + δ • f) L cap := by
  have := ((hd.smul hp).add (he.smul (sq_nonneg δ))).add (hf.smul hδ)
  rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, sub_add_cancel, sub_add_cancel,
    one_smul, one_smul] at this
  exact this

lemma VTip.lower (h : Y.VTip t κ L cap)
    (hδ : 0 ≤ δ) (hp : 0 ≤ 1 - δ - δ ^ 2) :
    Y.InTip (t.lower δ) L cap :=
  h.apex.mix h.deep h.shallow hδ hp

lemma VTip.upper (h : Y.VTip t κ L cap)
    (hδ : 0 ≤ δ) (hp : 0 ≤ 1 - δ - δ ^ 2) :
    Y.InTip (t.upper δ) L cap :=
  h.apex.mix h.deep h.apex hδ hp

lemma VTip.lower_le (h : Y.VTip t κ L cap) (hδ : 0 ≤ δ)
    (a : Y.param.Touch) :
    a.eval (t.lower δ) ≤ a.eval (t.upper δ) := by
  rw [← Tip.lower_map, ← Tip.upper_map]
  exact (h.good a).le hδ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip

variable {V W : Type*}

def augment [Add V] (t : Tip V) (v : V) : Tip V :=
  t.map (v + ·)

lemma augment_map [AddCommMonoid V] [AddCommMonoid W] [Module ℝ V] [Module ℝ W]
    (t : Tip V) (v : V) (f : V →ₗ[ℝ] W) :
    (t.augment v).map f = (t.map f).augment (f v) := by
  simp [map, augment]

lemma lower_augment [AddCommGroup V] [Module ℝ V] (t : Tip V) (v : V) (δ : ℝ) :
    (t.augment v).lower δ = v + t.lower δ := by
  simp only [lower, augment, map]
  module

lemma upper_augment [AddCommGroup V] [Module ℝ V] (t : Tip V) (v : V) (δ : ℝ) :
    (t.augment v).upper δ = v + t.upper δ := by
  simp only [upper, augment, map]
  module

lemma Good.augment {t : Tip ℝ} {κ : ℝ} (h : t.Good κ) (v : ℝ) :
    (t.augment v).Good κ := by
  rcases h with ⟨a,b,c,d,e⟩
  constructor <;> simp [Tip.augment, map, *]
  exact e

/-- A flat tip stays flat under any function. -/
lemma Flat.also {t : Tip V} (h : t.Flat) (f : V → W) : (t.map f).Flat :=
  ⟨congrArg _ h.1, congrArg _ h.2⟩

lemma Good.change_unit {t : Tip ℝ} {κ u : ℝ} (h : t.Good κ) (hu : 0 < u) :
    (t.map (u * ·)).Good (u * κ) := by
  constructor <;> simp only [map, ← mul_sub, mul_le_mul_iff_right₀ hu, mul_lt_mul_iff_right₀ hu]
  · exact h.shallow_le
  · exact h.shallow_high
  · exact h.deep_le
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.deep_high hu.le
  · exact h.safety

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG Insertion
variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Farm O} {t : Tip (VDivR Y.param)} {κ : ℝ}
  {L : EPicR Y.special.gd} {d cap cap' : VDivR Y.param}

lemma VTip.augment (h : Y.VTip t κ L cap)
    (hd : ∀ a : Y.param.Touch, 0 ≤ a.eval d) :
    Y.VTip (t.augment d) κ (Y.cl d + L) (d + cap) := by
  have aux : Y.InTip d (Y.cl d) d := ⟨hd, fun _ => le_rfl, by rw [sub_self]; exact zero_mem _⟩
  refine ⟨h.nonneg, fun a => ?_, aux.add h.apex, aux.add h.shallow, aux.add h.deep⟩
  rw [Tip.augment_map]
  exact (h.good a).augment _

lemma InTip.mono_cap (h : Y.InTip d L cap)
    (e : ∀ a : Y.param.Touch, a.eval cap ≤ a.eval cap') :
    Y.InTip d L cap' :=
  ⟨h.nonneg, fun a => (h.bound a).trans (e a), h.weak⟩

lemma VTip.mono_cap (h : Y.VTip t κ L cap)
    (e : ∀ a : Y.param.Touch, a.eval cap ≤ a.eval cap') :
    Y.VTip t κ L cap' :=
  ⟨h.nonneg, h.good, h.apex.mono_cap e, h.shallow.mono_cap e, h.deep.mono_cap e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
