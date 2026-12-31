module

public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Price.RankDef

/-!
# Top patches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.SubLine

open DG
universe u

/-- Right adjoint counterpart to PatchAPI.lan. -/
class TipAPI : Prop where
  ran {ι : Type} [Finite ι] {x y : ι → ℚ} {s t : Set (ι → ℚ)}
    (lt : ∀ i, x i < y i) (start : Set.Icc x y ⊆ s)
    (sub : s ⊆ t) (top : t ⊆ Set.Iic y)
    {d : ι → ℕ} {T : DGCat.{u}} [Stable T]
    (X : (cat d t T).Obj) (Y : (Probe.cat ℚ d T).Obj) :
    Function.Bijective ((trim d sub T).h.map (X := X) (Y := (restrict d t T).obj Y))

end OAI.NumberTheory.Langlands.Probe.SubLine

/-!
# Bounding arrow ranks by far-right evaluations
-/

namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

/-- Testing arrow ranks in probe prices over complete coefficients, on arrows
whose target has upper phase control on tests.

Uniform across all coefficient prices and even categories. The parameters are:
* probe dimensions d and upper-half plane parameter z;
* strictly positive gaps δ;
* lower bounds L on where to test (can request tests as far right as desired).

At any floor q, if on all tests Y has phases ≤ q+1−δ,
then ANY arrow targeting Y has rank at ANY floor p ≥ q+δ
bounded by K times a common bound for the ranks on tests at q.
-/
class ApertureAPI : Prop where
  aperture {ι : Type} [Fintype ι] (d : ι → ℕ) {z : ι → ℂ} (hz : z ∈ upper)
      {δ : ℝ} (hδ : 0 < δ) (L : ι → ℚ) :
    ∃ (s : Finset (ι → ℚ)) (K : ℝ), (∀ x ∈ s, L ≤ x) ∧ 0 < K ∧
      ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {V},
        View d (tests ℚ d A) P V → P.Complete →
        ∀ {p q : ℝ}, q + δ ≤ p →
        ∀ {X Y : (cat ℚ d A).triCat} (f : X ⟶ Y),
          (∀ x ∈ s, P.Low (q + 1 - δ) ((tests ℚ d A x).obj Y)) →
          ∀ {e : ℝ}, 0 ≤ e → (∀ x ∈ s, P.rk q ((tests ℚ d A x).map f) ≤ e) →
            (V z).rk p f ≤ K * e

export ApertureAPI (aperture)

end OAI.NumberTheory.Langlands.Probe
