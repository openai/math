module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric

/-!
# Family description on a fixed wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard Real Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {X Y : B.R.NG}

/-- The family test from §75.1 before imposing compatibility on
residue and lens poses. Use **ordered pairs in either order** in
the pitch estimate (with the scale `min`; equivalently shorter-time
argument first since changing sign preserves reduced rank). -/
structure Written (S : Retained) (f : ℝ → Mor X Y) : Prop where
  rat (t) : (B.R.ofNG X).Rat (B.R.ofNG Y) (f t)
  uniform : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ t u, dist t u < δ → B.R.rkNG (f t - f u) < ε
  pole : ∃ c : ℝ, ∀ t, B.arrowHeight (f t) ≤ c * exp t
  depth (p : Nat.Primes) : ∃ c : ℝ, 0 ≤ c ∧ (p ∈ S → c = 0) ∧
    ∀ t (e : Evaluations B p),
      ↑(-c * exp t) ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) (f t)
  pitch : ∃ V ∈ cofinite, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ V, ∀ (e : Evaluations B p) (t : ℝ) (j : ℤ),
      let u := t + j * log p.val
      ∀ d : ℝ, 0 < d → d ≤ c * log p.val * min (exp t) (exp u) →
        e.q (B.R.ofNG X) (B.R.ofNG Y) (f t - f u) d ≤ ε
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized]

abbrev Tells (S : Retained) (w : B.pool.Word)
    (f : ℝ → Mor w.baseObj w.baseObj)
    (x : Shadow.Families (T.right.scope.models S)) :=
  ∀ (a : Kept _ S) r, T.right.scope.Reads (fun t => B.put w (f t)) a.val r (x a)

/-- Background-reading assertion:
the family test exactly matches the horizontal scalar description.
It already implies compatibility on all poses; the allowed families
on a word, evaluated on poses, give precisely the stage background. -/
structure FamilyReading : Prop where
  horizontal (S : Retained) (h : Sᶜ.Finite) {X Y : B.R.NG}
    (f : ℝ → Mor X Y) :
    Written S f ↔
      Allowed T.low.wires.score T.low.circles S True (f 0) ∧
      ∀ t, f t = T.low.arrowTr (Multiplicative.ofAdd t,1) (f 0)
  compatible (S : Retained) (h : Sᶜ.Finite) (w : B.pool.Word)
    (f : ℝ → Mor w.baseObj w.baseObj) :
    Written S f → ∃ x, T.Tells S w f x
  background (S : Retained) (h : Sᶜ.Finite) (w : B.pool.Word) (x) :
    x ∈ (T.right.stage S).bg w.rows ↔ ∃ f, Written S f ∧ T.Tells S w f x
variable {T}

theorem FamilyReading.restrict_zero (h : T.FamilyReading) (S : Retained) (hs : Sᶜ.Finite) :
    Set.BijOn (fun f => f 0) {f : ℝ → Mor X Y | Written S f}
      {g | Allowed T.low.wires.score T.low.circles S True g} := by
  refine ⟨fun f e => ((h.horizontal S hs f).mp e).1, ?_, ?_⟩
  · intro f ef g eg e
    change f 0 = g 0 at e
    funext t
    rw [((h.horizontal S hs f).mp ef).2 t, ((h.horizontal S hs g).mp eg).2 t,e]
  · intro g hg
    change Allowed .. at hg
    let f t := T.low.arrowTr (Multiplicative.ofAdd t,1) g
    have k : f 0 = g := T.low.wires.score.tr_one hg.rat
    exact ⟨f,(h.horizontal S hs f).mpr (by rw [k]; exact ⟨hg,fun _ => rfl⟩),k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
