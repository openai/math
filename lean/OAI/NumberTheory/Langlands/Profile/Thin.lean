module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Thin increments

Regime of simultaneous shrinking of height and support radius (actual representatives).
Jobs include section tests after a prior condition (Paper 1, Proposition transfer:jets)
and approximating jets on small grades (Paper 2).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Profile

open Set Filter Function Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
variable {f g : Profile G} {z : TimeGroup G} {U V : Set (TimeGroup G)} {c d : ℝ}

/-- Thin at `z` with height ≤ `c` and localized by a neighborhood `U` of 1. -/
def Thin (f : Profile G) (U : Set (TimeGroup G)) (c : ℝ) (z : TimeGroup G) : Prop :=
  support f ⊆ {x | x * z⁻¹ ∈ U} ∧ ∀ x, f x ≤ c

theorem thin_one : Thin f U c 1 ↔ support f ⊆ U ∧ ∀ x, f x ≤ c := by simp [Thin]

theorem Thin.mono (h : Thin f U c z) (hU : U ⊆ V) (hc : c ≤ d) : Thin f V d z :=
  ⟨fun _ hx => hU (h.1 hx), fun x => (h.2 x).trans hc⟩

theorem thin_zero (hc : 0 ≤ c) : Thin (0 : Profile G) U c z := by
  simp only [Thin, coe_zero, support_zero, empty_subset, Pi.zero_apply]
  exact ⟨trivial, fun _ => hc⟩

theorem Thin.of_le (h : Thin f U c z) (hle : g ≤ f) : Thin g U c z := by
  refine ⟨fun x hx => h.1 ?_, fun x => (hle x).trans (h.2 x)⟩
  exact ((lt_of_le_of_ne (g.nonneg x) (Ne.symm hx)).trans_le (hle x)).ne'

theorem thin_right [BorelSpace G] [IsTopologicalGroup G] (w : TimeGroup G) :
    Thin (f.right w) U c (z * w) ↔ Thin f U c z := by
  constructor
  · intro h
    have he (x) : (f.right w) (x * w) = f x := by rw [right_apply, mul_inv_cancel_right]
    refine ⟨fun x hx => ?_, fun x => (he x).symm.trans_le (h.2 _)⟩
    have hx' : x * w ∈ support (f.right w) := by rw [mem_support, he]; exact hx
    simpa only [mem_ofPred, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using h.1 hx'
  · intro h
    refine ⟨fun x hx => ?_, fun x => h.2 (x * w⁻¹)⟩
    rw [mem_ofPred, mul_inv_rev, ← mul_assoc]
    exact h.1 hx

/-- Filter of profiles becoming thin at 1 (includes the zero profile). -/
def thin (G : Type*) [TopologicalSpace G] [MeasurableSpace G] [Group G] :
    Filter (Profile G) where
  sets := {S | ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧ ∀ f, Thin f U c 1 → f ∈ S}
  univ_sets := ⟨_, univ_mem, 1, one_pos, fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U, hU, c, hc, h⟩ hs
    exact ⟨U, hU, c, hc, fun f hf => hs (h f hf)⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, c, hc, h⟩ ⟨V, hV, d, hd, h'⟩
    exact ⟨_, inter_mem hU hV, min c d, lt_min hc hd,
      fun f hf => ⟨h f (hf.mono inter_subset_left (min_le_left ..)),
        h' f (hf.mono inter_subset_right (min_le_right ..))⟩⟩

theorem eventually_thin {P : Profile G → Prop} :
    (∀ᶠ f in thin G, P f) ↔
      ∃ U ∈ 𝓝 1, ∃ c : ℝ, 0 < c ∧ ∀ f, Thin f U c 1 → P f := Iff.rfl

theorem eventually_thin_mem (hU : U ∈ 𝓝 1) (hc : 0 < c) :
    ∀ᶠ f in thin G, Thin f U c 1 := eventually_thin.mpr ⟨U, hU, c, hc, fun _ => id⟩

instance : (thin G).NeBot := by
  constructor
  intro hbot
  have : (∅ : Set (Profile G)) ∈ thin G := by rw [hbot]; simp
  obtain ⟨_, _, _, hc, h⟩ := this
  exact h 0 (thin_zero hc.le)

end OAI.NumberTheory.Langlands.Profile
