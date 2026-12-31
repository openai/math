module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLow

/-!
# Paying stock on a road

A 1-dimensional width clearance suffices: choose nonnegative
linear forms anew for each cube (adapted to its one unary width).
Requires at least one panel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Eagle

open Pillar Wall ClockData PeakWidth
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}
variable {e : Eagle s Ω}

lemma Valid.hydrant (h : e.Valid) (panels : Nonempty S.clock.Panel)
    (x) (hx : e.P.O.wide x) (z)
    (horiz : total z = S.clock.bleed x)
    (flat : ap z = 0)
    (hx' : 0 ≤ mx z)
    (hy' : 0 ≤ my z) :
    ∃ f g, ∀ (b) (u), e.Usable u →
      (e.road u b f g).Mixable ∧
      (e.road u b f g).w x = z := by
  obtain ⟨i⟩ := panels
  let B := (LinearMap.proj i).comp (S.clock.span.comp S.clock.bleed)
  have pos (v) (hv : e.P.O.wide v) : 0 < B v := by
    have m := (h.band v hv).pos ((s.q.arr false).panelEquiv.symm i)
    simpa [B] using m
  let pump (r : ℝ) := (r / B x) • B
  have pay r : pump r x = r :=
    div_mul_cancel₀ _ (pos x hx).ne'
  have nn {r} (hr : 0 ≤ r) {v} (hv : e.P.O.wide v) : 0 ≤ pump r v :=
    mul_nonneg (div_nonneg hr (pos x hx).le) (pos v hv).le
  refine ⟨pump (mx z),pump (my z),fun b u hu => ⟨hu.road _ _ _ (fun _ hv =>
    ⟨nn hx' hv,nn hy' hv⟩), ?_⟩⟩
  exact PeakWidth.ext horiz.symm flat.symm (pay _) (pay _)

end OAI.NumberTheory.Langlands.LatticeModifications.Eagle
