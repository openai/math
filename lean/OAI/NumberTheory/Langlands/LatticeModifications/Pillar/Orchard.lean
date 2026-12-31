module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Tiles
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Geometry of a fee system

Raw signature reused at each level of the pricing argument, before choosing
cones or a model. Width space has coordinates σ (which can include ghost
colours or even jumps); users' width colours may map linearly to here.

`S` is a witnessing set for reading geometry, not the set of actual
samples. Speakers can e.g. restrict its fees to their available sites.

The predicate `leak` tells speakers which price differences they must upper
bound. A condition on it used here (in `Tail`) is robust under small width
perturbations, so eras and the final system can use *the same* selector.

-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

structure Orchard (σ : Type) where
  /-- Sites for fees. -/
  S : Type 1
  /-- Linear space of model fees. -/
  costs : Submodule ℝ (S → ℝ)
  /-- Eligible widths (can include aperture restrictions). -/
  wide : (σ → ℝ) → Prop
  /-- If true, don't require fees be nonnegative. -/
  credit : Prop
  /-- Weak curvature. -/
  weak : (σ → ℝ) → (S → ℝ) → Prop
  /-- Interior curvature on some model. -/
  hot : (σ → ℝ) → (S → ℝ) → Prop
  /-- Dimension (need this many plus one axes for pairing). -/
  dim : ℕ
  /-- Total mass. -/
  gross : (σ → ℝ) → ℝ
  /-- Energy prediction, formal off the weak cone. -/
  pay : (σ → ℝ) → (S → ℝ) → ℝ
  /-- Certified tests `leak x a b r`: cost of `b` after paying `a`
  should be at most `r` (in the application `x` wide, `a` and `b`
  valid, `a ≤ b`). -/
  leak : (σ → ℝ) → (S → ℝ) → (S → ℝ) → ℝ → Prop

namespace Orchard
variable {σ : Type} (O : Orchard σ)

abbrev Fee := O.S → ℝ

structure Valid (a : O.Fee) : Prop where
  mem : a ∈ O.costs
  nonneg : ¬ O.credit → 0 ≤ a

structure Live (x : σ → ℝ) (a : O.Fee) : Prop where
  wide : O.wide x
  valid : O.Valid a
  weak : O.weak x a

/-- A selector test. Uniform in vertical shift; width can be perturbed
after selecting slice size h. -/
structure Tail (x : σ → ℝ) (a F : O.Fee) (r : ℝ) : Prop where
  mem : F ∈ O.costs
  nonneg : 0 ≤ F
  le_one : F ≤ 1
  leaks : ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ᶠ y in 𝓝 x, ∀ c, O.leak y (addC a c) (addC a c + h • F) (h * (r + ε))

/-- Receipt below the cap. Keep a strict margin for pairing perturbations. -/
def Below (cap : WithTop ℝ) (a : O.Fee) : Prop :=
  ∃ b : ℝ, ↑b < cap ∧ ∀ s, a s ≤ b

/-- Elementary behaviour (all costs, not just eligible ones).
`hot` means positive curvature on *some* model; not asserted
preserved when adding a weak fee on a *different* model. -/
structure Sound : Prop where
  wide_add {x y} : O.wide x → O.wide y → O.wide (x + y)
  wide_smul {x} {t : ℝ} : O.wide x → 0 < t → O.wide (t • x)
  const_mem (r : ℝ) : (fun _ ↦ r) ∈ O.costs
  bounded {a} : a ∈ O.costs → O.Below ⊤ a
  mem {x a} : O.weak x a → a ∈ O.costs
  weak_zero : O.weak 0 0
  weak_add {x y a b} :
    O.weak x a → O.weak y b → O.weak (x + y) (a + b)
  weak_smul {x a} {t : ℝ} : O.weak x a → 0 ≤ t → O.weak (t • x) (t • a)
  weak_shift {x a} : O.weak x a → ∀ c, O.weak x (addC a c)
  hot_weak {x a} : O.hot x a → O.weak x a
  hot_shift {x a} : O.hot x a → ∀ c, O.hot x (addC a c)
  hot_smul {x a} {t : ℝ} : O.hot x a → 0 < t → O.hot (t • x) (t • a)
  hot_nhds {x a} : O.hot x a → ∀ᶠ y in 𝓝 x, O.hot y a
  gross_nonneg {x} : O.wide x → 0 ≤ O.gross x
  gross_continuous : Continuous O.gross
  pay_zero (x) : O.pay x 0 = 0
  pay_shift {a} : a ∈ O.costs →
    ∀ x c, O.pay x (addC a c) = O.pay x a + c * O.gross x
  pay_continuous {a} : a ∈ O.costs → Continuous fun x ↦ O.pay x a
  /-- A hot increase, small in amplitude and predicted cost. -/
  hot_raise {x a} : O.wide x → O.weak x a → ∀ {ε : ℝ}, 0 < ε →
    ∃ b, O.hot x b ∧ a ≤ b ∧ b ≤ addC a ε ∧ |O.pay x b - O.pay x a| < ε

  /-- After adding enough width one can absorb arbitrary fees (and
  arbitrary other widths) into interior curvature. -/
  carry {x} : O.wide x → ∀ {a}, a ∈ O.costs → ∀ y,
    ∀ᶠ t : ℝ in atTop, ∃ b, O.Valid b ∧ O.hot (t • x) b ∧ O.hot (y+t • x) (a+b)

/-- Unadjusted eligible widths have weak curvature. -/
def Free : Prop := ∀ ⦃x⦄, O.wide x → O.weak x 0

variable {O} {a b : O.Fee} {x y : σ → ℝ} {cap : WithTop ℝ}

lemma Valid.zero : O.Valid 0 :=
  ⟨O.costs.zero_mem, fun _ => le_rfl⟩

lemma Valid.add (ha : O.Valid a) (hb : O.Valid b) : O.Valid (a+b) :=
  ⟨O.costs.add_mem ha.mem hb.mem, fun h s => add_nonneg (ha.nonneg h s) (hb.nonneg h s)⟩

lemma Valid.smul (ha : O.Valid a) {r : ℝ} (hr : 0 ≤ r) : O.Valid (r • a) :=
  ⟨O.costs.smul_mem _ ha.mem, fun h s => mul_nonneg hr (ha.nonneg h s)⟩

lemma Sound.shift_mem (S : O.Sound) (ha : a ∈ O.costs) (r : ℝ) :
    addC a r ∈ O.costs :=
  O.costs.add_mem ha (S.const_mem _)

lemma Valid.shift (ha : O.Valid a) (S : O.Sound) {r : ℝ} (hr : 0 ≤ r) :
    O.Valid (addC a r) :=
  ⟨S.shift_mem ha.mem _, fun h s => add_nonneg (ha.nonneg h s) hr⟩

lemma Valid.up (ha : O.Valid a) (hb : b ∈ O.costs) (h : a ≤ b) :
    O.Valid b :=
  ⟨hb, fun g => le_trans (ha.nonneg g) h⟩

lemma Live.mem (ha : O.Live x a) : a ∈ O.costs := ha.valid.mem

lemma Live.add (ha : O.Live x a) (hb : O.Live y b) (S : O.Sound) :
    O.Live (x+y) (a+b) :=
  ⟨S.wide_add ha.wide hb.wide, ha.valid.add hb.valid, S.weak_add ha.weak hb.weak⟩

lemma Live.smul (ha : O.Live x a) (S : O.Sound) {r : ℝ} (hr : 0 < r) :
    O.Live (r • x) (r • a) :=
  ⟨S.wide_smul ha.wide hr, ha.valid.smul hr.le, S.weak_smul ha.weak hr.le⟩

lemma Live.shift (ha : O.Live x a) (S : O.Sound) {r : ℝ} (hr : 0 ≤ r) :
    O.Live x (addC a r) :=
  ⟨ha.wide, ha.valid.shift S hr, S.weak_shift ha.weak _⟩

lemma Below.mono (hb : O.Below cap b) (h : a ≤ b) : O.Below cap a :=
  let ⟨r, hr, hrb⟩ := hb
  ⟨r, hr, fun s => le_trans (h s) (hrb s)⟩

lemma Below.slack (ha : O.Below cap a) :
    ∃ ε : ℝ, 0 < ε ∧ O.Below cap (addC a ε) := by
  obtain ⟨b, hb, hb'⟩ := ha
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  lift c to ℝ using (ne_of_lt <| lt_of_lt_of_le hc le_top)
  replace hbc := WithTop.coe_lt_coe.mp hbc
  exact ⟨c-b, sub_pos.mpr hbc, c, hc, fun s =>
    calc
      _ = a s + (c-b) := rfl
      _ ≤ b + (c-b) := by gcongr; exact hb' s
      _ = _ := add_sub_cancel ..⟩

/-- Increase to hot below the cap. -/
lemma Live.to_hot (ha : O.Live x a) (S : O.Sound) (hc : O.Below cap a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b, O.Live x b ∧ O.Below cap b ∧ O.hot x b ∧
      a ≤ b ∧ b ≤ addC a ε ∧ |O.pay x b - O.pay x a| < ε := by
  obtain ⟨δ, hd, hc'⟩ := hc.slack
  obtain ⟨b, hb, hab, hba, hpay⟩ :=
    S.hot_raise ha.wide ha.weak (lt_min hd hε)
  have h := S.hot_weak hb
  have hc'' := hc'.mono (hba.trans <| fun s => by
    exact add_le_add (le_refl (a s)) (min_le_left δ ε))
  refine ⟨b, ⟨ha.wide, ha.valid.up (S.mem h) hab, h⟩, hc'', hb, hab,
    hba.trans ?_, lt_of_lt_of_le hpay (min_le_right _ _)⟩
  exact fun s => add_le_add (le_refl (a s)) (min_le_right _ _)

lemma Free.live (f : O.Free) (w : O.wide x) : O.Live x 0 :=
  ⟨w, .zero, f w⟩

lemma Sound.carry_live (s : O.Sound) (wx : O.wide x) (ha : O.Valid a) (wy : O.wide y) :
    ∀ᶠ t : ℝ in atTop, ∃ b, O.Live (t • x) b ∧ O.Live (y+t • x) (a+b) := by
  filter_upwards [s.carry wx ha.mem y, eventually_gt_atTop (0 : ℝ)] with t hb ht
  obtain ⟨b, vb, h, h'⟩ := hb
  have w := s.wide_smul wx ht
  exact ⟨b, ⟨w, vb, s.hot_weak h⟩, ⟨s.wide_add wy w, ha.add vb, s.hot_weak h'⟩⟩

end Orchard
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
