module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductCompactAPI

/-!
# Splitting level for wires and intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace OpenClassification

variable {H : Subgroup (J → T.K)} (hc : T.OpenClassification H)
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
include hc

/-- A Lie-target cocycle on the invariant subsystem splits in the completed
product. The invariant subsystem and the splitting cells are all at one tuple of
Lie levels (so this is in fact a splitting at that stage). -/
theorem split_wires
    {p : (T.compactFix H).sys.Label (X ⊗ₒ X) G}
    (hp : (T.compactFix H).sys.IsCocycle X p) :
    ∃ u, (T.prod J).Splits X ((T.compactFix H).incl.label p) u ∧
      ∃ q : J → LieQuotient T.K,
        T.compactFix H ≤ T.stages (fun j => .lie (q j)) ∧
        (T.stages (fun j => .lie (q j))).HasLabel u := by
  obtain ⟨φ,hφ⟩ := hc.toClassification.represents hp
  obtain ⟨u,hu⟩ := hc.classes.splits hp
  obtain ⟨q,hq⟩ := hc.lie_level φ
  have hl := (hc.toClassification.splitting_level hp hφ hu φ.ker).mpr (Set.Subset.refl _)
  exact ⟨u,hu,q,fun _ _ h => hq (fun k _ => h k trivial),fun D => hq (hl D)⟩

/-- Same statement on intervals of the invariant subsystem. A cell lies at a
stage when its lift from the interval does, for any presentation of the interval
in the invariant category as a subquotient of the image of a wire (`LiesIn`). -/
theorem split_intervals
    (N : Screen (T.compactFix H).incl) {A : N.base.cat}
    {p : N.ground.Label (A ⊗ₒ A) G}
    (hp : N.ground.IsCocycle A p) :
    ∃ u, N.fieldSys.Splits A (N.rise.label p) u ∧
      ∃ q : J → LieQuotient T.K,
        T.compactFix H ≤ T.stages (fun j => .lie (q j)) ∧
        ∀ D, N.LiesIn (T.stages (fun j => .lie (q j))) (u.cell D) := by
  obtain ⟨b,m,c⟩ := hc.intervals N
  obtain ⟨φ,hφ⟩ := c.represents hp
  obtain ⟨u,hu⟩ := c.classes.splits hp
  obtain ⟨q,hq⟩ := hc.lie_level φ
  have hl := (c.splitting_level hp hφ hu φ.ker).mpr (Set.Subset.refl _)
  exact ⟨u,hu,q,fun _ _ h => hq (fun k _ => h k trivial), fun D _ _ i π hi hp' =>
    hq ((m.liesIn_fix _ _).mpr (hl D) i π hi hp')⟩

end OpenClassification
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
