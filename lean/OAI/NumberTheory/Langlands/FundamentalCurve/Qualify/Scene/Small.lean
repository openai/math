module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
public import OAI.SetTheory.Langlands.SmallIndex.Small

/-!
# Parameters of continuum size
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open Cardinal

theorem gate_small (L) : SmallIndex (Gate L) :=
  (SmallIndex.box L).prod SmallIndex.real

variable {ι : Type} {F : Filter ι} [CardinalInterFilter F (Order.succ 𝔠)]

/-- `gather s (fun x => ..)` when inferring resulting forall. -/
theorem gather {α : Type} (s : SmallIndex α) {p : α → ι → Prop}
    (h : ∀ x, ∀ᶠ i in F, p x i) : ∀ᶠ i in F, ∀ x, p x i :=
  s.eventually h

omit [CardinalInterFilter F (Order.succ 𝔠)] in
theorem guardP {q : Prop} {p : q → ι → Prop}
    (h : ∀ x, ∀ᶠ i in F, p x i) : ∀ᶠ i in F, ∀ x, p x i := by
  by_cases x : q
  · exact (h x).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ e => (x e).elim

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
