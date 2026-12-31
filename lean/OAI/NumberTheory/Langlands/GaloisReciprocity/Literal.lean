module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Interpret
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
import OAI.NumberTheory.Langlands.FRep.RootsClass
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Literal local parameters for the reciprocity statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands
open Langlands.GlobalLanglandsGroup _root_.NumberField
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- At a finite place, twisting the LLC parameter by the norm-power is
precisely applying LLC to the local representation twisted by the norm-power. -/
theorem finite_parameter_eq [LocalReciprocity] [LocalReciprocityGL]
    (σ : RealCusp F n) (v : FinPlace F) :
    σ.params.finite v =
      localRec ((σ.π.loc v).toIrr.twist (LocalChar.normPow v.Comp σ.exponent)) := by
  rw [(LocalReciprocityGL.isRec _).twist, LocalChar.toParam_normPow, ← Param.twist_sp,
    Param.one_sp_zero, Param.mul_twist, mul_one]
  rfl

def restrictedInfinity (f : InfFamily F) (τ : F →+* ℂ) : FRep ℂ ℂˣ :=
  (f (InfinitePlace.mk τ)).rep.comp
    (Param.complexIn (archExtension τ)).toMonoidHom

def algebraicLine (a : ℤ × ℤ) : FRep ℂ ℂˣ :=
  .line {
    toFun := fun z => z.val ^ a.1 * conj z.val ^ a.2
    map_one' := by simp
    map_mul' := by intros; simp [mul_zpow]; ring
  }

/-- Direct sum in any `toList` order. -/
def algebraicLines (t : Multiset (ℤ × ℤ)) : FRep ℂ ℂˣ :=
  .pi fun i => algebraicLine (t.toList.get i)

lemma restrictedInfinity_iso_iff
    (f : InfFamily F) (τ : F →+* ℂ) (t : Multiset (ℤ × ℤ)) :
    (restrictedInfinity f τ).Iso (algebraicLines t) ↔ ∀ z : ℂˣ,
      (f (InfinitePlace.mk τ)).char (Param.complexIn (archExtension τ) z) =
        (t.map fun a => z.val ^ a.1 * conj z.val ^ a.2).sum := by
  unfold restrictedInfinity algebraicLines algebraicLine
  rw [((Param.semisimple_rep _).comp_time (Param.isContinuous_rep _) _).iso_iff_char_eq
    (.pi fun _ => FRep.semisimple_line _), funext_iff]
  apply forall_congr' fun z => ?_
  simp only [FRep.char_comp, Param.char_rep, FRep.char_pi, Finset.sum_apply,
    FRep.char_line]
  let g (a : ℤ × ℤ) := z.val ^ a.1 * conj z.val ^ a.2
  rw [← List.sum_ofFn]
  have he : (t.map g).sum = (List.ofFn (g ∘ t.toList.get)).sum := by
    rw [← List.map_ofFn, List.ofFn_get]
    conv => lhs; rw [← Multiset.coe_toList t]
    rfl
  rw [show _ = _ from he]
  rfl

/-- Literal L-algebraicity condition. -/
theorem lAlg_iff_lines (σ : RealCusp F n) :
    σ.LAlg ↔ ∀ τ, ∃ t, (restrictedInfinity σ.params.infinite τ).Iso (algebraicLines t) := by
  simp_rw [restrictedInfinity_iso_iff, ← algebraic_weights_iff, ← all_lIntegral_iff]
  rfl

variable {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
variable {X : FRep (QpBar p) (AbsGal F)}
variable [PeriodRings] {w : ℤ} {f : InfFamily F}

theorem lines_iff (τ : F →+* QpBar p) :
    (restrictedInfinity f (ι.toRingHom.comp τ)).Iso
      (algebraicLines ((X.ht τ).map fun a => (a, -w-a))) ↔
      archWeightsOf f (ι.toRingHom.comp τ) =
        (X.ht τ).map fun a => (w+2*a, -(w : ℂ)/2) := by
  have e : algWeight ∘ (fun a => (a, -w-a)) = (fun a => (w+2*a, -(w : ℂ)/2)) := by
    funext a
    dsimp [algWeight]
    push_cast; congr 1 <;> ring
  rw [restrictedInfinity_iso_iff, ← algebraic_weights_iff, Multiset.map_map, e]
  rfl

/-- Literal angle condition. -/
theorem InfiniteMatch.lines (h : InfiniteMatch ι X w f) (τ : F →+* QpBar p) :
    (restrictedInfinity f (ι.toRingHom.comp τ)).Iso
      (algebraicLines ((X.ht τ).map fun a => (a, -w-a))) := by
  rw [restrictedInfinity_iso_iff]
  intro z
  rw [Multiset.map_map]
  exact h.complex_char τ z

/-- The signs formula with *any* choice of prolongation. -/
theorem InfiniteMatch.real_conj (h : InfiniteMatch ι X w f) {v : InfinitePlace F}
    (hv : v.IsReal) (e : ClosureHom F v.Comp) (he : e.base = algebraMap ..) :
    ι (X.char (e.galMap (AbsGal.archConj v.Comp))) =
      Complex.I ^ w * (f v).char (LocalWeil.j v.Comp) := by
  obtain ⟨_, rfl⟩ := v.loc.exists_auto e he.symm
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, X.char_conj']
  exact h.signs v hv

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup _root_.Polynomial Polynomial

/-- det(1-T Sat) from a Satake multiset. -/
def satPoly (s : Multiset ℂ) : ℂ[X] :=
  (s.map (1 - C · * X)).prod

private lemma rev (s : Multiset ℂ) (h : 0 ∉ s) :
    (satPoly s).reverse.roots = s := by
  have he : (satPoly s).reverse = (s.map (X - C ·)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp [satPoly, reverse_one]
    | @cons a s ih =>
        simp only [Multiset.mem_cons, not_or] at h
        rw [satPoly, Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain,
          ← satPoly, ih h.2, Multiset.map_cons, Multiset.prod_cons]
        congr 1
        rw [sub_eq_neg_add, ← neg_mul, ← map_neg, ← C_1, reverse_add_C,
          reverse_mul_X, reverse_C, natDegree_mul (by simp [Ne.symm h.1]) X_ne_zero]
        simp [sub_eq_neg_add]
  rw [he, roots_multiset_prod_X_sub_C]

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Polynomial criterion from def : g-polynomial. We write det(1-TA)
as usual by reversing the characteristic polynomial (for Satake, product
from roots), with base change and substitution. -/
theorem normalized_match_iff [IsobarSatake] (ι : QpBar p ≃+* ℂ)
    (V : FRep (QpBar p) (AbsGal F)) (w : ℤ) (I : Isobar F)
    (v : FinPlace F) (hv : V.Good v) (hi : I.Unramified v)
    (g : AbsGal v.Comp)
    (hg : AbsGal.degree _ g = Multiplicative.ofAdd (-1)) :
    I.satake v = normalizedRoots ι V w v ↔
      satPoly (I.satake v) = (((V.loc v).euler g).map ι.toRingHom).comp
        (C ((v.q : ℂ)^(-(w : ℂ)/2)) * X) := by
  have he : (V.loc v).ρ g = (V.loc v).ρ (AbsGal.gFrob _) :=
    FRep.Unramified.eq_of_degree hv.2 (by simp [hg])
  have hp : (V.loc v).euler g = V.euler v.gFrob := by rw [FRep.euler, FRep.charpoly, he]; rfl
  let c := (v.q : ℂ)^(-(w : ℂ)/2)
  have e : ((V.euler v.gFrob).map ι.toRingHom).comp (C c * X) =
      satPoly (normalizedRoots ι V w v) := by
    rw [FRep.euler_eq]
    change _ = satPoly ((V.roots v.gFrob).map fun x => c * ι x)
    induction V.roots v.gFrob using Multiset.induction_on with
    | empty => simp [satPoly]
    | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, mul_comp, ih]
        simp [satPoly]
        left
        ring
  rw [hp, e]
  refine ⟨congrArg _, fun h => ?_⟩
  rw [← rev (I.satake v) ?_, h, rev]
  · have hc : c ≠ 0 := by
      unfold c
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (lt_trans zero_lt_one v.one_lt_q).ne')]
      exact Complex.exp_ne_zero _
    change 0 ∉ ((V.roots v.gFrob).map fun x => c * ι x)
    simp [hc]
  · rw [IsobarSatake.satake _ _ hi]
    exact FRep.zero_notMem_roots _ _

open _root_.Filter
/-- Compatibility of normalized criterion with any direct sum presentation.
In particular, the manuscript prescription "isobaric sum of normalized
cuspidal matches of constituents" gives the normalized match. -/
lemma isobarMatch_pi {ι : QpBar p ≃+* ℂ}
    {V : FRep (QpBar p) (AbsGal F)} {w : ℤ} {D : Type} [Fintype D]
    {Y : D → FRep (QpBar p) (AbsGal F)} {I : D → Isobar F}
    (he : V.Iso (.pi Y)) (h : ∀ d, IsobarMatch ι (Y d) w (I d)) :
    IsobarMatch ι V w (∑ d, I d) := by
  unfold IsobarMatch at *
  filter_upwards [eventually_all.mpr h] with v hv
  have plus (s : Finset D) : (∑ d ∈ s, I d).satake v = ∑ d ∈ s, (I d).satake v := by
    classical
    induction s using Finset.induction_on <;> simp [*]
  rw [plus]
  simp_rw [hv, normalizedRoots, FRep.gFrobRoots, he.roots, FRep.roots_pi]
  classical
  induction (Finset.univ (α := D)) using Finset.induction_on <;> simp [*]

end OAI.NumberTheory.Langlands.GaloisReciprocity
