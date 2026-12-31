module

public import OAI.NumberTheory.Langlands.Search.Params

/-!
# Successive choices with outer scales

An extension principle for finitely many coordinates. Also an abstract
near-maximization lemma for bids with a fixed (standard) scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

open Filter

lemma prefix_scales {d : ℕ} {X : Type*} [Nonempty X] (P : X → Fin d → ℕ → Prop)
    (step : ∀ x a, ∀ᶠ j in UFrame.omega.f, ∃ y,
      P y a j ∧ ∀ b, b < a → ∀ k, P x b k → P y b k) :
    ∀ᶠ js in (scales d).f, ∃ x, ∀ a, P x a (js a) := by
  induction d generalizing X with
  | zero => exact Eventually.of_forall fun _ => ⟨Classical.ofNonempty,fun a => a.elim0⟩
  | succ d ih =>
    rw [scales_succ]
    filter_upwards [step Classical.ofNonempty 0] with j hj
    let Y := {x // P x 0 j}
    have : Nonempty Y := by obtain ⟨y,hy,-⟩ := hj; exact ⟨⟨y,hy⟩⟩
    have rest : ∀ᶠ js in (scales d).f, ∃ x : Y, ∀ a, P x.val a.succ (js a) := by
      apply ih (fun x : Y => fun a => P x.val a.succ)
      intro x a
      filter_upwards [step x.val a.succ] with k hk
      obtain ⟨y,hy,h⟩ := hk
      exact ⟨⟨y,h 0 a.succ_pos j x.property⟩,hy,
        fun b hb => h b.succ (Fin.succ_lt_succ_iff.mpr hb)⟩
    filter_upwards [rest] with js h
    obtain ⟨x,hx⟩ := h
    refine ⟨x.val,?_⟩
    intro a
    cases a using Fin.cases
    · simpa using x.property
    · simpa using hx _

lemma prefix_exists {d : ℕ} {X : Type*} [Nonempty X] (P : X → Fin d → Prop)
    (step : ∀ x a, ∃ y, P y a ∧ ∀ b, b < a → P x b → P y b) :
    ∃ x, ∀ a, P x a := by
  have h := prefix_scales (fun x a _ => P x a) (fun x a => Eventually.of_forall fun _ => by
    obtain ⟨y,hy,h⟩ := step x a
    exact ⟨y,hy,fun b hb _ => h b hb⟩)
  exact h.exists.choose_spec

/-- Near-maximize a bounded score. Choices are organized by standard
indices j. A sequence competing against each such index need not compete
against nonstandard indices. -/
lemma near_max {I : Type} (U : UFrame I) {X : I → Type*} [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → ℝ) (P : ℕ → ∀ i, X i → Prop)
    (hf : ∀ᶠ i in U.f, ∀ x, f i x ∈ Set.Icc 0 1)
    (hne : ∀ᶠ i in U.f, ∃ x, P 0 i x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ∀ i, X i, (∃ j, ∀ᶠ i in U.f, P j i (x i)) ∧
      ∀ j, ∀ᶠ i in U.f, ∀ y, P j i y → f i y ≤ f i (x i) + ε := by
  let s := {t | ∃ j, ∀ᶠ i in U.f, ∃ x, P j i x ∧ t ≤ f i x}
  have n : s.Nonempty := by
    refine ⟨0, 0, ?_⟩
    filter_upwards [hf,hne] with i h e
    obtain ⟨x,hx⟩ := e
    exact ⟨x,hx,(h x).1⟩
  have b : BddAbove s := by
    refine ⟨1,?_⟩
    rintro t ⟨j,h⟩
    obtain ⟨i,hi,x,_,hx⟩ := (hf.and h).exists
    exact hx.trans (hi x).2
  obtain ⟨t,⟨j,h⟩,ht⟩ := exists_lt_of_lt_csSup n (sub_lt_self (sSup s) hε)
  obtain ⟨x,hx⟩ := U.eventually_exists.mp h
  refine ⟨x,⟨j,hx.mono fun _ e => e.1⟩,fun k => ?_⟩
  have bound : ∀ᶠ i in U.f, ¬∃ y, P k i y ∧ t + ε ≤ f i y :=
    Ultrafilter.eventually_not.mpr fun h =>
      (sub_lt_iff_lt_add.mp ht).not_ge (le_csSup b ⟨k,h⟩)
  filter_upwards [hx,bound] with i hi he y hy
  exact (le_of_not_ge fun le => he ⟨y,hy,le⟩).trans (add_le_add hi.2 le_rfl)

end OAI.NumberTheory.Langlands.Search.Tile
