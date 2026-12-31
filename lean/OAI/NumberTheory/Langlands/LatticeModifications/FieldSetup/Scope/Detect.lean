module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height

/-!
# Real period test and residual separation

API for the geometric part of P4 `force:labels`.
If even the fine detector misses a separation, we can put the two
sites in identical label-and-degree gauge, up to a resulting offset.
The residual discrepancy then appears on a definite clock interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Matrix MGL Digit _root_.MeasureTheory _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Quake

variable {q : l.Quake} {s : Bool}

/-- The strings agree after reduction. Expressed by congruence at
some positive depth. -/
def SameReduction (x y : q.String s) : Prop :=
  ∃ d > 0,
    (∀ i, Coset.Close (Fr.ideal p d) (x.lat i) (y.lat i)) ∧
    (∀ i, Coset.Close (Fr.ideal p d) (x.aux i) (y.aux i))

namespace Site

variable (x y : q.Site s)

/-- Common label and degree. -/
def Common : Prop :=
  x.label = y.label ∧ x.plate.degree = y.plate.degree

/-- Detector failed to find a separation in the main summand. -/
def Hidden (d : S.Dial) (m : ℕ) (R σ : ℝ) : Prop :=
  ∀ u ∈ (x.plate.period d none m).ml, ‖u.1‖ ≤ R/8 →
    ∃ v ∈ (y.plate.period d none (-m)).ml, ‖u.1 - v.1‖ < 100 * σ

/-- Amount of slit with reduction mismatch, as in the path inequality. -/
def mismatch (d : S.Dial) (b : Option S.clock.Aux) (j : ℝ) : ℝ :=
  let M := (x.path d b j).M
  let N := (y.path d b j).M
  volume.real {u ∈ slit p |
    ¬ ∃ t > 0, Fr.SubAt t (M u) (N u) ∧ Fr.SubAt t (N u) (M u)}

variable {x y}

lemma Common.base (h : x.Common y) : x.base = y.base :=
  congrArg (fun d ↦ (toAuto_surjective d).choose) h.1

lemma Common.period (h : x.Common y) (d b j) :
    (x.path d b j).Λ = (y.path d b j).Λ := by
  cases b
  · change x.plate.mainΛ d = y.plate.mainΛ d
    have e : x.plate.h = y.plate.h := h.base
    rw [Plate.mainΛ,Plate.mainΛ, Plate.adjust, Plate.adjust, e, h.2]
  · rfl

lemma Common.rung (h : x.Common y) (b m) : x.plate.rung b m = y.plate.rung b m := by
  cases b with
  | some => rfl
  | none =>
    suffices x.plate.mainRat = y.plate.mainRat from congrArg (_ * ·) this
    rw [Plate.mainRat,Plate.mainRat,show x.plate.h = y.plate.h from h.base]

end Site
end Quake

open Quake

/-- Offset and marking changes, slit mismatch and marking reconstruction. -/
structure Detection (l : S.Scope p) : Prop where
  window {q : l.Quake} {s} (x : q.Site s) (w) (d b j) :
    (x.path d b j).Fully ((x.window w).path d b j) (S.move b w.1)⁻¹
  thick {U : Set l.J} (hU : IsCompact U) :
    ∃ k : ℕ, ∀ {q : l.Quake} {s} (x : q.Site s) (w : l.Window),
      w.2.1 ∈ U → ∀ {n}, x.plate.Thick n → (x.window w).plate.Thick (n + k)
  mismatch {a : S.QuakeShape} {s} {D : Set S.clock.Color}
      (hD : IsCompact D) (hd : ∀ t ∈ D, Ordered p a s t) :
    ∃ δ > 0, ∀ {q : l.Quake}, q.shape = a → ∀ {x y : q.Site s},
      x.Common y → ¬ SameReduction x.string y.string →
      ∃ b, ∀ t ∈ D, ∀ v j, δ ≤ x.mismatch y (S.dial t v) b j
  unique {U : Set l.J} (hU : IsCompact U)
      {D : Set (AutoSpace S.n F)} (hD : IsCompact D) :
    ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ {q : l.Quake} {s} {x : q.Site s}, x.label ∈ D →
      Set.InjOn (fun w => ((x.window w).label, (x.window w).plate.degree))
        {w | w.1 ∈ V ∧ w.2.1 ∈ U}
  hidden : ∃ c > (0 : ℝ), ∀ n m : ℕ, ∀ B : ℝ, ∀ K : Set (FinGL S.n F), IsCompact K →
    ∃ U : Set l.J, IsCompact U ∧
    ∃ A > (0 : ℝ), ∃ e : ℕ, ∀ {q : l.Quake} {s} {x y : q.Site s}
      {H R σ : ℝ}, 1 ≤ H → A * H ^ e ≤ R → 0 < σ → A * H ^ e * σ ≤ 1 →
      x.label ∈ S.roof K H → y.label ∈ S.roof K H →
      x.plate.Thick n → y.plate.Thick n →
      ∀ {t : S.clock.Color} {v}, ‖t‖ ≤ B → x.Hidden y (S.dial t v) m R σ →
      ∃ w : l.Window, (x.window w).Common y ∧
        w.1 ∈ S.chart.cube (c * σ/R) ∧ w.2.1 ∈ U

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
