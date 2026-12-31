module

import OAI.FieldTheory.Langlands.Fixed
public import OAI.NumberTheory.Langlands.CompanionsDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Companions across coefficients from reciprocity
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FieldTheory.Langlands

open Filter GlobalLanglandsGroup

/-- Two inputs from P7. -/
class ArithmeticInput [PeriodRings] : Prop where
  properties {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric →
    (X.Simple → ∀ ι : QpBar p ≃+* ℂ, ∃ w, X.HasWeight ι w) ∧
    ∀ j : AlgClosure ℚ →+* QpBar p, ∀ᶠ v in cofinite,
      ∃ u, (Multiset.map j u) = X.aFrobRoots v

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
  {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {P : Param (ZF K e)}

omit [PeriodRings] in
theorem comparisons (j : AlgClosure ℚ →+* QpBar p) (j' : AlgClosure ℚ →+* QpBar q) :
    ∃ (ι : QpBar p ≃+* ℂ) (κ : QpBar q ≃+* ℂ), ∀ x, ι (j x) = κ (j' x) := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  have := countable_of_isAlgebraic ℚ (AlgClosure ℚ)
  obtain ⟨κ,h⟩ := exists_padic_complex_comparison j' (ι.toRingHom.comp j)
  exact ⟨ι,κ,fun x => (h x).symm⟩

theorem Satake.transfer (h : Satake ι X P) (c : X.Companions j Y j')
    (a : ∀ x, ι (j x) = κ (j' x)) : Satake κ Y P := by
  apply Satake.of_arithmetic
  filter_upwards [h.arithmetic, c.roots] with v hv hc
  obtain ⟨u,e,e'⟩ := hc
  rw [hv, ← e, ← e', Multiset.map_map, Multiset.map_map]
  exact congrArg (Multiset.map · u) (funext a)

theorem Satake.companions [ArithmeticInput] (h : Satake ι X P) (g : Satake κ Y P)
    (a : ∀ x, ι (j x) = κ (j' x))
    (x : X.Geometric) (y : Y.Geometric) (s : X.Semisimple) (t : Y.Semisimple) :
    X.Companions j Y j' := by
  refine ⟨x,y,s,t,?_⟩
  filter_upwards [h.arithmetic,g.arithmetic,(ArithmeticInput.properties x).2 j]
    with _ hx hy ⟨u,e⟩
  refine ⟨u,e,Multiset.map_injective κ.injective ?_⟩
  rw [← hy,hx,← e,Multiset.map_map,Multiset.map_map]
  congr 1
  exact (funext a).symm

variable [Weak K] [LiftAPI K] [SatakeAPI K]

theorem transfer_aut (c : X.Companions j Y j')
    (a : ∀ x, ι (j x) = κ (j' x)) :
    aut K e κ Y = aut K e ι X :=
  ((satake K e ι c.left).transfer c a).aut_eq

variable (K) in
include K in
theorem companions_basic (c : X.Companions j Y j') :
    FRep.Companions.Basic X j Y j' := by
  obtain ⟨ι,κ,a⟩ := comparisons j j'
  let e := ClosureHom.of (algebraMap ℚ F)
  have h := satake K e ι c.left
  have g := h.transfer c a
  exact {
    dim := h.dim.symm.trans g.dim
    unique d := g.left_unique (h.transfer d a)
      c.right.isContinuous d.right.isContinuous c.ss' d.ss'
    simple := by
      rw [← aut_simple_iff K e ι c.left, ← aut_simple_iff K e κ c.right, g.aut_eq]
  }

variable [ArithmeticInput] [GeoAPI] [ArchAPI K] [ArchMatch K]

theorem aut_lAlg (s : X.Semisimple) (x : X.Geometric) : (aut K e ι X).LAlg := by
  revert x
  refine s.induction (P := fun X => X.Geometric → (aut K e ι X).LAlg) ?_ ?_ ?_
  · intro X Y i ih y
    rw [← ((satake K e ι y).of_iso i).aut_eq]
    exact ih (i.geometric_iff.mpr y)
  · intro _
    rw [(Satake.zero K e ι).aut_eq]
    exact Param.lAlg_zero
  · intro X Y h _ ih xy
    obtain ⟨x,y⟩ := FRep.geometric_prod_iff.mp xy
    rw [((satake K e ι x).prod (satake K e ι y)).aut_eq]
    obtain ⟨w,hw⟩ := (ArithmeticInput.properties x).1 h ι
    exact ((ArchMatch.spec (K := K) e x hw).1.lAlg).add (ih y)

variable (K)
include K

theorem companions_theorem [Backward K] : CompanionsTheorem where
  exists_right := by
    intro F _ _ p q _ _ X x s j j'
    obtain ⟨ι,κ,a⟩ := comparisons j j'
    let e := ClosureHom.of (algebraMap ℚ F)
    have hy : AutImage κ (aut K e ι X) := Backward.autImage κ (aut_lAlg s x)
    obtain ⟨Y,y,t,g⟩ := hy.semisimple
    exact ⟨Y,(satake K e ι x).companions g a x y s t⟩
  basic := companions_basic K

end OAI.NumberTheory.Langlands.GaloisReciprocity
