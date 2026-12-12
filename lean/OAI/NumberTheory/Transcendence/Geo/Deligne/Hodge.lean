module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap

/-!
# Complex Hodge filtration

Defined from the algebraic filtration and the period map. We collect the
unconditional properties here, as well as compatibility for
maps of realizations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {K L : Type} [Field K] [Field L]
    (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Complex Hodge filtration on Betti cohomology. -/
def F (p : ℤ) : Submodule ℂ (X.HB (Sp.pt s) ℂ i) :=
  (X.FD i p).spanMap (X.period s i)

lemma spanMap_FD (p : ℤ) : (X.FD i p).spanMap (X.period s i) = X.F s i p := rfl

lemma period_mem_F {p : ℤ} {x} (hx : x ∈ X.FD i p) :
    X.period s i x ∈ X.F s i p :=
  Submodule.mem_spanMap_of_mem _ hx

lemma antitone_F : Antitone (X.F s i) :=
  fun _ _ h => Submodule.spanMap_mono _ (X.antitone_FD i h)

lemma F_eq_bot_of_lt {p : ℤ} (h : ∀ a, i - X.deg a < p) :
    X.F s i p = ⊥ := by
  rw [F, X.FD_eq_bot_of_lt i h, Submodule.spanMap_bot]

lemma FD_eventually_bot : ∃ p, X.FD i p = ⊥ := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun a => i - X.deg a)).bddAbove
  exact ⟨m+1, X.FD_eq_bot_of_lt i (fun _ =>
    lt_of_le_of_lt (hm (Set.mem_range_self _)) (by omega))⟩

lemma F_eventually_bot : ∃ p, X.F s i p = ⊥ := by
  obtain ⟨p,h⟩ := X.FD_eventually_bot i
  exact ⟨p, by rw [F, h, Submodule.spanMap_bot]⟩

lemma F_le_iff (p : ℤ) (T : Submodule ℂ (X.HB (Sp.pt s) ℂ i)) :
    X.F s i p ≤ T ↔ X.FD i p ≤ T.comap (X.period s i) :=
  Submodule.spanMap_le_iff_le_comap

lemma maps_F {Y : Cell (SchFT L)} {t : L →+* ℂ} {j p q : ℤ}
    (a : X.HD i → Y.HD j) {ρ : ℂ →+* ℂ}
    (b : X.HB (Sp.pt s) ℂ i →ₛₗ[ρ] Y.HB (Sp.pt t) ℂ j)
    (h : ∀ x, Y.period t j (a x) = b (X.period s i x))
    (ha : ∀ ⦃x⦄, x ∈ X.FD i p → a x ∈ Y.FD j q) :
    X.F s i p ≤ (Y.F t j q).comap b := by
  rw [F_le_iff]
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_comap, ← h]
  exact Y.period_mem_F _ _ (ha hx)

end OAI.NumberTheory.Transcendence.Cell
