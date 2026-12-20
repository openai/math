module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.X
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

/-- Cyclotomic constants. -/
def cycConst : Subfield ℂ :=
  Subfield.closure {x | ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1}

/-- The modular function field with cyclotomic coefficients. -/
def Xcyc : Subfield X := based cycConst

class Generic : Prop where
  curve [DecidableEq Xcyc] :
    ∃ E : WeierstrassCurve Xcyc, ∃ _ : E.IsElliptic,
      E.IsShortNF ∧ Transcendental ℚ E.j ∧
      ∀ n : ℕ, n ≠ 0 →
        ∃ P : ZMod n × ZMod n →+ E.toAffine.Point, Function.Injective P

lemma mem_cyc_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ cycConst := Subfield.subset_closure ⟨n, hn, hx⟩

lemma alg_cyc {x : ℂ} (hx : x ∈ cycConst) : IsAlgebraic ℚ x := by
  have h : cycConst ≤ (algebraicClosure ℚ ℂ).toSubfield := by
    apply Subfield.closure_le.mpr
    rintro z ⟨n, hn, hz⟩
    exact mem_algebraicClosure_iff.mpr
      (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (by rw [hz]; exact isAlgebraic_one))
  exact mem_algebraicClosure_iff.mp (h hx)

lemma Xcyc_not_const {f : Xcyc} (hf : Transcendental ℚ f) :
    (f : X) ∉ Set.range constX := by
  rintro ⟨c, hc⟩
  have hm : constX c ∈ based cycConst := hc.symm ▸ f.prop
  have ha : IsAlgebraic ℚ (constX c) := IsAlgebraic.algHom
    (IsScalarTower.toAlgHom ℚ ℂ X) (alg_cyc (constX_mem_based.mp hm))
  let i := IsScalarTower.toAlgHom ℚ Xcyc X
  exact hf ((isAlgebraic_algHom_iff i i.injective).mp (show IsAlgebraic ℚ (f : X) from hc ▸ ha))

lemma Xcyc_root (n : ℕ) (hn : n ≠ 0) : ∃ z : Xcyc, IsPrimitiveRoot z n := by
  have h := Complex.isPrimitiveRoot_exp n hn
  refine ⟨⟨_, constX_mem_based.mpr (mem_cyc_of_pow_eq_one hn h.pow_eq_one)⟩,
    (IsPrimitiveRoot.map_iff_of_injective Xcyc.subtype.injective).mp ?_⟩
  exact h.map_of_injective constX.injective

end OAI.NumberTheory.RankCircuits.XL.Analytic
