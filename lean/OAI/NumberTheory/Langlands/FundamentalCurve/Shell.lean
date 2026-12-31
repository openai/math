module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Separation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Loss
public import OAI.NumberTheory.Langlands.FundamentalCurve.Booster.BoostGrade
public import Mathlib.Topology.Algebra.Group.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
# Abstract orbital separation

Suppose we have positive packets of arbitrarily small group support, with associated
spectator readings through points; readings are supported on the corresponding translates
and dominated by degree (on torsion). Also the readings vary continuously, are monotone,
and we can ensure a reading as seen by any specified nongeneric point is nontrivial on torsion.

This implies nongeneric points are maximal, and orbit maps on these points are open.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Set Filter Topology ArithmeticIntersections Arith

variable {R : Arith} {G : Type} [TopologicalSpace G]

/-- Spectator reading paid for by degree. -/
structure PaidReading (a : R.C → ℝ) : Prop where
  read : IsReading a
  spectator : Spectator a
  paid (M) [IsTorsion M] : a M ≤ R.deg M

/-- Spectator reading paid for by degree and carrying compact point support. -/
structure HasBacking (a : R.C → ℝ) (A : Set (Point R)) : Prop extends PaidReading a where
  compact : IsCompact A
  supported : (PointTest.booster R).Supported (fun t => t.via a) A

/-- Set of translates. -/
def translates (g : G → Point R → Point R) (V : Set G) (x : Point R) : Set (Point R) :=
  (fun z => g z x) '' V

/-- Nontrivial on torsion. -/
def SeesTorsion (a : R.C → ℝ) : Prop :=
  ∃ M, IsTorsion M ∧ 0 < a M

/-- Probe family for one packet. -/
structure IsShell (g : G → Point R → Point R) (V : Set G) (a : Point R → R.C → ℝ) : Prop where
  backing (x) : HasBacking (a x) (translates g V x)
  mono : Monotone a
  cont (M : R.C) : Continuous (fun x => a x M)

variable [Group G]

/-- Criterion for orbital separation. -/
structure Shells (g : G → Point R → Point R) : Prop where
  one (x) : g 1 x = x
  mul (z w x) : g (z * w) x = g z (g w x)
  fixed (z) : g z (.generic _) = .generic _
  orbit (x) : Continuous fun z => g z x
  small (x) (hx : ¬ x.IsGeneric) (U : Set G) (hu : U ∈ 𝓝 1) :
    ∃ V ⊆ U, ∃ a, IsShell g V a ∧ SeesTorsion (a x)

variable {a b : R.C → ℝ} {A B : Set (Point R)}

theorem HasBacking.separates (ha : HasBacking a A) (hb : HasBacking b B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ y ≤ x) :
    SeparatesReadings a b := by
  intro ε he
  obtain ⟨t,high,low⟩ := hb.supported.separate ha.compact hb.compact
    (fun x hx y hy => Point.exists_resp_lt (h x hx y hy)) he ε he
  exact ⟨t, ha.supported.high _ _ high, low⟩

/-- A witness object separates from all paid readings separable by tests. -/
theorem PaidReading.witness (ha : PaidReading a) (pos : SeesTorsion a) :
    ∃ M, IsTorsion M ∧ 0 < a M ∧ ∀ b, PaidReading b →
      SeparatesReadings a b → b M < a M / 2 := by
  obtain ⟨N,inst,p⟩ := pos
  by_contra! bad
  have all (k : ℕ) : ∀ M, IsTorsion M → (k : ℝ)/2 * a M ≤ R.deg M := by
    induction k with
    | zero =>
      intro M _
      simpa using R.deg_nonneg M
    | succ k ih =>
      intro M instM
      rcases (ha.read.nonneg M).eq_or_lt with z | pM
      · rw [← z, mul_zero]
        exact R.deg_nonneg M
      obtain ⟨b,hb,sep,hi⟩ := bad M instM pM
      have h := sep.budget ha.read ha.spectator hb.read hb.spectator
        (IsBoundedSize.degree R).toIsTorsionSize
        (c := (k : ℝ)/2) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        zero_le_one (fun M i => ih M i) (by simpa using hb.paid) M
      push_cast
      linarith only [hi,h]
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * R.deg N / a N)
  linarith only [(div_lt_iff₀ p).mp hk, all k N inst]

namespace Shells

variable {g : G → Point R → Point R} (h : Shells g)
include h

theorem translate_ng {x : Point R} (hx : ¬ x.IsGeneric) (z) : ¬ (g z x).IsGeneric := by
  rw [Point.isGeneric_iff] at hx ⊢
  intro e
  have := congrArg (g z⁻¹) e
  rw [← h.mul, inv_mul_cancel, h.one, h.fixed] at this
  exact hx this

theorem maximal {x y : Point R} (hx : ¬ x.IsGeneric) (le : x ≤ y) : x = y := by
  by_contra ne
  obtain ⟨t,lt⟩ := Point.exists_resp_lt (x := y) (y := x) (fun hy => ne (le.antisymm hy))
  obtain ⟨b,hb,hb'⟩ := exists_between lt
  let U := {z | t.resp (g z y) < b ∧ b < t.resp (g z x)}
  have hu : U ∈ 𝓝 1 :=
    ((isOpen_lt (t.continuous_resp.comp (h.orbit y)) continuous_const).inter
      (isOpen_lt continuous_const (t.continuous_resp.comp (h.orbit x)))).mem_nhds
      ⟨by simpa [h.one] using hb, by simpa [h.one] using hb'⟩
  obtain ⟨V,hV,f,hf,pos⟩ := h.small x hx U hu
  have sep : SeparatesReadings (f x) (f y) := by
    apply (hf.backing x).separates (hf.backing y)
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ cmp
    exact ((hV hw).1.trans (hV hz).2).not_ge (t.antitone cmp)
  obtain ⟨M,_,p,G⟩ := (hf.backing x).toPaidReading.witness pos
  linarith only [p,hf.mono le M,G _ (hf.backing y).toPaidReading sep]

theorem orbit_mem [IsTopologicalGroup G] {x : Point R} (hx : ¬ x.IsGeneric)
    (U : Set G) (hu : U ∈ 𝓝 1) : translates g U x ∈ 𝓝 x := by
  have c : Continuous (fun p : G × G => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
  obtain ⟨V,hV,W,hW,s⟩ := mem_nhds_prod_iff.mp
    (c.continuousAt.preimage_mem_nhds (x := (1,1)) (t := U) (by simpa using hu))
  obtain ⟨K,hK,f,hf,pos⟩ := h.small x hx (V ∩ W) (inter_mem hV hW)
  obtain ⟨M,_,p,T⟩ := (hf.backing x).toPaidReading.witness pos
  have ng : {y : Point R | y ≠ Point.generic R} ∈ 𝓝 x :=
    isClosed_singleton.isOpen_compl.mem_nhds (Point.isGeneric_iff.not.mp hx)
  filter_upwards [ng, (hf.cont M).continuousAt.eventually
    (lt_mem_nhds (half_lt_self p))] with y hy high
  by_contra no
  apply high.not_gt
  apply T _ (hf.backing y).toPaidReading
  apply (hf.backing x).separates (hf.backing y)
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ cmp
  have e : g w y = g z x := h.maximal (h.translate_ng (Point.isGeneric_iff.not.mpr hy) _) cmp
  apply no
  refine ⟨w⁻¹*z, @s (w,z) ⟨(hK hw).1,(hK hz).2⟩, ?_⟩
  change g (w⁻¹*z) x = y
  rw [h.mul, ← e, ← h.mul, inv_mul_cancel, h.one]

theorem open_orbit [IsTopologicalGroup G] {x : Point R} (hx : ¬ x.IsGeneric) :
    IsOpenMap (fun z => g z x) := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have V : (fun w => w * z) ⁻¹' U ∈ 𝓝 1 :=
    (hu.preimage (continuous_id'.mul continuous_const)).mem_nhds (by simpa using hz)
  refine mem_of_superset (h.orbit_mem (h.translate_ng hx z) _ V) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w*z,hw,h.mul ..⟩

end Shells

theorem Point.seesTorsion {x : Point R} (hx : ¬x.IsGeneric) : SeesTorsion x := by
  contrapose! hx
  intro X
  refine le_antisymm ?_ (x.rk_le X)
  have e := (R.tors X).short
  have h : x (R.tors X).obj ≤ 0 :=
    le_of_not_gt (fun p => hx ⟨_, inferInstance, p⟩)
  refine (x.short_le e).trans ?_
  rw [x.apply_bundle (R.tors X).quot, R.rk_exact e, IsTorsion.rk_eq (R.tors X).obj]
  exact add_le_add h le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve
