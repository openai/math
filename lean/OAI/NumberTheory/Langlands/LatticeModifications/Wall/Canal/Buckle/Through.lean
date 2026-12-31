module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# A partition of labels controlling all specializations of one inspector
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle

open AG AG.Space

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}

/-- Equality of partition cells implies equality of picks for
any home inspector which agrees with a specialization after field extension. -/
lemma through (hO : O.Valid) (p : Reading D O) {A : R.Alg} [PerfectRing A R.p]
    (v : Inspector S A) :
    ∃ (ι : Type) (_ : Finite ι) (f : D.Stone → ι), IsLocallyConstant f ∧
      ∀ ⦃K : R.Alg⦄ [PerfectRing K R.p] [Nontrivial K]
        ⦃u : Inspector S (baseAlg R.k)⦄ (g : A ⟶ K),
        v.map g = u.map (fromBase K) →
        ∀ ⦃d e⦄, f d = f e → p.pick u d = p.pick u e := by
  have hc : IsLocallyConstant (p.pick v) :=
    IsLocallyConstant.iff_isOpen_fiber.mpr (p.lc v)
  let f : D.Stone → Set.range (p.pick v) := Set.rangeFactorization _
  refine ⟨_, hc.range_finite, f, ?_, ?_⟩
  · apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    convert p.lc v y.val using 1
    exact Set.ext fun _ => Subtype.ext_iff
  · intro K _ _ u g he d e h
    have := hO.charted.fpqcSheaf
    have heq : O.sp.map (fromBase K) (p.pick u d) =
        O.sp.map (fromBase K) (p.pick u e) := by
      rw [p.map, p.map, ← he, ← p.map, ← p.map]
      exact congrArg _ (congrArg Subtype.val h)
    exact Subtype.ext (base_test O.space K (congrArg Subtype.val heq))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle
