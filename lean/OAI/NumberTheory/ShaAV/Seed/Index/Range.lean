module

public import OAI.NumberTheory.ShaAV.PV.Forms
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Interpolation on projective sets

Given an arbitrary family of regular scalar functions presented with a
degree bound on a closed locus cut out in bounded degree, we want to know
that only finitely many joint values occur. Further, if the locus itself
is finite, we want to bound its cardinality polynomially in the degree.

Both facts have the same proof. Use a linear Macaulay bound to see that on
this locus, multiplication by any such function preserves the space of
forms of degree `m`, for some (large, but linear in the degree bound) `m`.
This bounds the number of joint values by the dimension of this space:
one can separate the values by interpolation without leaving it.
-/

@[expose] public section
noncomputable section
namespace SAV.Index

open Module

private lemma value_count {k A V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (e : A → Dual k V) (q : A → ι → k)
    (he : ∀ x, ∃ v, e x v ≠ 0)
    (hmul : ∀ i v, ∃ w, ∀ x, e x w = q x i * e x v) :
    (Set.range q).Finite ∧ (Set.range q).ncard ≤ finrank k V := by
  classical
  choose x hx using fun t : Set.range q => t.property
  have li : LinearIndependent k (fun t => e (x t)) := by
    rw [linearIndependent_iff']
    intro s c h t ht
    have sep (s : Finset (Set.range q)) (hne : t ∉ s) :
        ∃ v, e (x t) v ≠ 0 ∧ ∀ u ∈ s, e (x u) v = 0 := by
      induction s using Finset.induction with
      | empty => simpa using he (x t)
      | @insert u s _ ih =>
        obtain ⟨v, h₁, h₂⟩ := ih (fun h => hne (Finset.mem_insert_of_mem h))
        have : q (x t) ≠ q (x u) := by
          rw [hx, hx]
          exact fun h => hne ((Subtype.ext h).symm ▸ Finset.mem_insert_self u s)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp this
        obtain ⟨w, hw⟩ := hmul i v
        refine ⟨w - q (x u) i • v, ?_, ?_⟩
        · rw [map_sub, map_smul, hw, smul_eq_mul, ← sub_mul]
          exact mul_ne_zero (sub_ne_zero_of_ne hi) h₁
        · intro u' hu'
          rcases Finset.mem_insert.mp hu' with rfl | h
          · simp [hw]
          · simp [hw, h₂ _ h]
    obtain ⟨v, h₁, h₂⟩ := sep (s.erase t) (Finset.notMem_erase _ _)
    have hv := LinearMap.congr_fun h v
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem t ht] at hv
    · exact (mul_eq_zero.mp hv).resolve_right h₁
    · intro u hu hne
      simp [h₂ _ (Finset.mem_erase.mpr ⟨hne, hu⟩)]
  haveI := li.finite
  letI := Fintype.ofFinite (Set.range q)
  exact ⟨Set.toFinite _, by simpa using li.fintype_card_le_finrank⟩

/-- The piece of the Macaulay bound used here, at degrees `D ≤ m`. -/
structure Spans (X : PV) (D m : ℕ) : Prop where
  positive : 0 < D
  le : D ≤ m
  span {f : X → X → ℂ} {d : X → ℕ} (hd : ∀ x, d x ≤ D) (hf : ∀ x, f x ∈ X.forms (d x))
      (hne : ∀ x, f x x ≠ 0) :
    X.forms m ≤ Submodule.span ℂ {p | ∃ x, ∃ g ∈ X.forms (m - d x), p = g * f x}

/-- Cut out by forms of degree ≤ D. -/
def Cut (X : PV) (S : Set X) (D : ℕ) : Prop :=
  ∀ x ∉ S, ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧ ∀ y ∈ S, f y = 0

/-- A scalar function admitting charts in degree ≤ D. -/
def Charted (X : PV) {S : Set X} (D : ℕ) (q : S → ℂ) : Prop :=
  ∀ x : S, ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧
    ∃ g ∈ X.forms d, ∀ y : S, g y = q y * f y

variable {X : PV} {S : Set X} {D m : ℕ}

private lemma extends_product (hm : Spans X D m) (hS : Cut X S D)
    {q : S → ℂ} (hq : Charted X D q) (p : X.forms m) :
    ∃ p' : X.forms m, ∀ y : S, p'.val y = q y * p.val y := by
  have charts (x : X) :
      ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧
        ∃ g ∈ X.forms d, ∀ y : S, g y = q y * f y := by
    by_cases hx : x ∈ S
    · exact hq ⟨x, hx⟩
    · obtain ⟨d, hd, f, hf, hn, he⟩ := hS x hx
      exact ⟨d, hd, f, hf, hn, 0, Submodule.zero_mem _, fun y => by simp [he y y.prop]⟩
  choose d hd f hf hn g hg he using charts
  obtain ⟨p, hp⟩ := p
  change ∃ p' : X.forms m, ∀ y : S, p'.val y = q y * p y
  have h := hm.span hd hf hn hp
  clear hp
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x, a, ha, rfl⟩ := hp
    have hbound := (hd x).trans hm.le
    have hmem : a * g x ∈ X.forms m := by
      simpa only [Nat.sub_add_cancel hbound] using X.mul_mem ha (hg x)
    exact ⟨⟨_, hmem⟩, fun y => by
      change a y * g x y = _
      rw [he, Pi.mul_apply, mul_left_comm]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨a + b, fun y => by simp [ha y, hb y, mul_add]⟩
  | smul r _ _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨r • a, fun y => by simp [ha y, mul_left_comm]⟩

/-- The dimension of the space of forms bounds the number of joint values. -/
lemma finite_range {ι : Type*} (hm : Spans X D m) (hS : Cut X S D) (q : S → ι → ℂ)
    (hq : ∀ i, Charted X D (fun y => q y i)) :
    (Set.range q).Finite ∧ (Set.range q).ncard ≤ finrank ℂ (X.forms m) := by
  refine value_count (fun x : S => (LinearMap.proj x.val).comp (X.forms m).subtype) q ?_
    (fun i p => extends_product hm hS (hq i) p)
  intro x
  have : X.var (X.lead x) ^ m ∈ X.forms m := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) m
  exact ⟨⟨_, this⟩, by simp [PV.var]⟩

/-- On a finite locus, ratios of linear forms separate points; this bounds the cardinality. -/
lemma ncard_le (hm : Spans X D m) (hS : Cut X S D) (hfin : S.Finite) :
    S.ncard ≤ finrank ℂ (X.forms m) := by
  haveI : Infinite ℂ := Infinite.of_injective _ CharZero.cast_injective
  haveI := hfin.fintype
  obtain ⟨p, hp, hn⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (X.forms 1)
    (fun x : S => LinearMap.proj x.val) (fun x => ⟨_, X.var_mem (X.lead x), by simp [PV.var]⟩)
  change ∀ x : S, p x ≠ 0 at hn
  let q (x : S) := fun i => X.coord x i / p x
  have hq (i) : Charted X D (fun x => q x i) := fun x =>
    ⟨1, hm.positive, p, hp, hn x, _, X.var_mem i, fun y => (div_mul_cancel₀ _ (hn y)).symm⟩
  have inj : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    refine X.ext (fun i j => ?_)
    have eq (i) : X.coord x i = q y i * p x := by
      rw [← h]
      exact (div_mul_cancel₀ _ (hn x)).symm
    rw [eq i, eq j]
    unfold q
    ring
  rw [← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective inj]
  exact (finite_range hm hS q hq).2

end SAV.Index
