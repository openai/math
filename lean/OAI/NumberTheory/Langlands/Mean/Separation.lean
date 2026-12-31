module

public import OAI.NumberTheory.Langlands.MeanBasic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Additive separation by a finitely additive mean.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

variable {α : Type*}

/-- Additive separation criterion. No real coefficients required in the hypothesis.
In applications addition may correspond to multiplication of functions.

If `P` includes unbounded functions, the hypothesis `hnp` tests those too,
but the conclusion only pertains to bounded functions. -/
theorem exists_nonpos (P : (α → ℝ) → Prop) (h0 : P 0)
    (ha : ∀ ⦃f g⦄, P f → P g → P (fun x => f x + g x))
    (hnp : ∀ f, P f → ∀ c : ℝ, (∀ x, c ≤ f x) → c ≤ 0) :
    ∃ μ : Mean α, ∀ f, P f → HasBound f → μ f ≤ 0 := by
  have hs : Nonempty α := by
    by_contra! h
    exact not_le_of_gt zero_lt_one (hnp 0 h0 1 isEmptyElim)
  let x₀ := hs.some
  let B : Submodule ℝ (α → ℝ) :=
    { carrier := {f | HasBound f}
      zero_mem' := HasBound.const (α := α) (0 : ℝ)
      add_mem' := fun {f g} hf hg => HasBound.add (f := f) (g := g) hf hg
      smul_mem' := fun c f hf => HasBound.const_mul (f := f) hf c }
  -- A cone: functions f such that −t*f is dominated by P up to a bounded
  -- error (uniform in t≥0).
  let good (f : B) := ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ∃ u, P u ∧ ∀ x, -t * f.val x ≤ u x + C
  have good_pos (f : B) (hf : ∀ x, 0 ≤ f.val x) : good f := by
    refine ⟨0, fun t ht => ⟨0, h0, fun x => ?_⟩⟩
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hf x)
  let s : PointedCone ℝ B :=
    { carrier := {f | good f}
      zero_mem' := good_pos 0 (fun _ => le_rfl)
      add_mem' := by
        rintro f g ⟨C, hC⟩ ⟨D, hD⟩
        refine ⟨C + D, fun t ht => ?_⟩
        obtain ⟨u, hu, h⟩ := hC t ht
        obtain ⟨v, hv, h'⟩ := hD t ht
        refine ⟨_, ha hu hv, fun x => ?_⟩
        change -t * (f.val x + g.val x) ≤ _
        linarith only [h x, h' x]
      smul_mem' := by
        rintro ⟨c, hc⟩ f ⟨C, hC⟩
        refine ⟨C, fun t ht => ?_⟩
        obtain ⟨u, hu, h⟩ := hC _ (mul_nonneg ht hc)
        refine ⟨u, hu, fun x => ?_⟩
        change -t * (c * f.val x) ≤ _
        linarith only [h x] }
  let D : Submodule ℝ B :=
    { carrier := {f | ∀ x, f.val x = f.val x₀}
      zero_mem' := fun _ => rfl
      add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
      smul_mem' := fun c _ hf x => congrArg (c * ·) (hf x) }
  let L := ((LinearMap.proj x₀).comp B.subtype).toPMap D
  let k (r : ℝ) : L.domain := ⟨⟨fun _ => r, HasBound.const r⟩, fun _ => rfl⟩
  have hn (f : L.domain) (hf : f.val ∈ s) : 0 ≤ L f := by
    rcases hf with ⟨C, hC⟩
    by_contra! h
    have hp := neg_pos.mpr h
    obtain ⟨t, ht⟩ := exists_nat_gt (C / -L f)
    replace ht := (div_lt_iff₀ hp).mp ht
    obtain ⟨u, hu, hu'⟩ := hC t (by positivity)
    refine (sub_pos.mpr ht).not_ge (hnp u hu _ fun x => ?_)
    have he : f.val.val x = L f := f.prop x
    have := hu' x
    rw [he] at this
    linarith only [this]
  have hd (f : B) : ∃ g : L.domain, g.val + f ∈ s := by
    obtain ⟨c, hc⟩ := (show HasBound f.val from f.prop).lower
    exact ⟨k (-c), good_pos _ fun x => show 0 ≤ -c + f.val x by linarith only [hc x]⟩
  obtain ⟨l, hl, h⟩ := riesz_extension s L hn hd
  obtain ⟨m, hm⟩ := l.exists_extend
  have hm' (f : B) : m f.val = l f := DFunLike.congr_fun hm f
  let μ : Mean α :=
    { toLinearMap := m
      const' := fun c => (hm' (k c)).trans (hl (k c))
      mono' := by
        intro f g hf hg hfg
        change m f ≤ m g
        rw [← sub_nonneg, ← map_sub]
        let u : B := ⟨g - f, hg.sub hf⟩
        exact (h u (good_pos _ fun x => sub_nonneg.mpr (hfg x))).trans (hm' u).ge }
  refine ⟨μ, fun f pf hf => ?_⟩
  change m f ≤ 0
  rw [← neg_nonneg, ← map_neg]
  suffices z : good ⟨-f, hf.neg⟩ from (h _ z).trans (hm' _).ge
  have pn (n : ℕ) : P (fun x => n * f x) := by
    induction n with
    | zero => simpa [Pi.zero_def] using h0
    | succ n ih => simpa [add_mul] using ha ih pf
  obtain ⟨C, hC⟩ := hf.upper
  refine ⟨max C 0, fun t ht => ⟨_, pn ⌊t⌋₊, fun x => ?_⟩⟩
  change -t * -f x ≤ _
  have h₁ := sub_nonneg.mpr (Nat.floor_le ht)
  have h₂ : t - (⌊t⌋₊ : ℝ) < 1 := by linarith only [Nat.lt_floor_add_one t]
  have h₃ := (hC x).trans (le_max_left C 0)
  linarith only [mul_le_mul_of_nonneg_left h₃ h₁,
    mul_le_mul_of_nonneg_right h₂.le (le_max_right C 0)]

end OAI.NumberTheory.Langlands.Mean
