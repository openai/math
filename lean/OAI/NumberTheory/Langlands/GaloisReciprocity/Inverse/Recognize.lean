module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GeoAPI

import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Expansion
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Integral
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.ParamRoots
import Mathlib.Data.Multiset.Fintype

/-!
# Recognition by packet expansion

* All powers enter the semisimplicity argument for the translates.
* Expand the function into a packet and use Weak per term.
* Identify the coefficients with multiplicities by strong multiplicity one
  (we have Frobenius windows, so can use first traces for this step,
  across all weights).
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open GlobalLanglandsGroup _root_.Filter

private theorem mult_extract {G : Type} [Group G] [TopologicalSpace G]
    (P : Param G) (hp : P.Simple) :
    ∃ m : (G → ℂ) →ₗ[ℂ] ℂ, ∀ Q : Param G, m Q.char = P.mult Q := by
  classical
  let v (i : {Q : Param G // Q.Simple}) := i.val.char
  have hv : LinearIndependent ℂ v := by
    unfold v
    simp_rw [← Param.char_rep]
    exact FRep.linearIndependent_char _ (fun i => i.property)
      (fun i j h e => h (Subtype.ext (Param.ext (by simpa using e.char))))
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination ℂ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv)
  refine ⟨(Finsupp.lapply ⟨P, hp⟩).comp L, fun Q => ?_⟩
  induction Q using Param.simple_induction with
  | zero => simp
  | add A B ha hb => rw [Param.char_add, map_add, ha, hb]; simp
  | simple Q hq =>
    have e := LinearMap.congr_fun hL (Finsupp.single ⟨Q, hq⟩ 1)
    simp [v] at e
    simp [e, Finsupp.single_apply, hq.mult, eq_comm]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [HasLoc K] [LocSM1 K] {e : ClosureHom ℚ ℚ}

private theorem reconstruct {J : Type*} [Fintype J]
    (P : Param (ZF K e)) (Q : J → Param (ZF K e)) (c : J → ℂ)
    (hs : ∀ j, (Q j).Simple) (hi : Function.Injective Q)
    (h : ∀ᶠ v in cofinite,
      P.char (aFrob K e v) = ∑ j, c j * (Q j).char (aFrob K e v)) :
    P = ∑ j, (Q j).mult P • Q j ∧ ∀ j, ((Q j).mult P : ℂ) = c j := by
  classical
  have he : P.char = ∑ j, c j • (Q j).char := by
    funext z
    have := LocSM1.sum_char_aFrob (Option.elim · P Q) (Option.elim · (-1) c)
      (degreeOne_le_cofinite (by
        filter_upwards [h] with v hv
        simp [Fintype.sum_option, hv])) z
    simpa [Fintype.sum_option, neg_add_eq_zero, Finset.sum_apply] using this
  have coeff (j) : ((Q j).mult P : ℂ) = c j := by
    obtain ⟨m, hm⟩ := mult_extract (Q j) (hs j)
    rw [← hm, he, map_sum]
    simp [hm, (hs _).mult, hi.eq_iff]
  refine ⟨Param.ext ?_, coeff⟩
  rw [he]
  simp only [Param.char_sum, Param.char_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, coeff]

variable {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
    {P : Param (ZF K e)} {ι : QpBar p ≃+* ℂ}

omit [LocSM1 K] in
private theorem semisimple [PNT.FrobeniusDensity] (hf : FrobeniusFunction f)
    (h : ∀ᶠ v : FinPlace ℚ in cofinite, ∀ n : ℕ, 0 < n →
      P.char (aFrob K e v ^ n) = ι (f (v.aFrob ^ n))) :
    (translateRep hf.finite).Semisimple := by
  classical
  have hd := PNT.FrobeniusDensity.dense_arithmetic (degreeOne_le_cofinite h)
  apply Reverse.semisimple_powers hf.continuous hf.finite P.dim hd
  rintro _ ⟨v, hv, x, rfl⟩
  let m := P.roots (aFrob K e v)
  let b : Fin P.dim ≃ m := (Fintype.equivFinOfCardEq
    ((Multiset.card_coe m).trans (P.card_roots _))).symm
  refine ⟨fun i => ι.symm (b i), fun i => (map_ne_zero _).mpr ?_, fun n hn => ?_⟩
  · intro he
    exact P.zero_notMem_roots _ (he ▸ (Multiset.coe_mem (x := b i)))
  · change f ((x * v.aFrob * x⁻¹)^n) = _
    apply ι.injective
    rw [conj_pow, hf.central, inv_mul_cancel_left, ← hv n hn,
      ← P.sum_roots, Param.roots_pow, map_sum]
    simp only [map_pow, ι.apply_symm_apply]
    exact (congrArg Multiset.sum (m.map_univ (· ^ n))).symm.trans
      (b.sum_comp (fun z => (z : ℂ)^n)).symm

/-- If f gives all power traces and has geometric translates,
use packet expansion to recognize f as a character, with Satake match to P. -/
theorem recognize_powers [PNT.FrobeniusDensity]
    [PeriodRings] [Weak K] [SatakeAPI K] [LiftAPI K] [GeoAPI]
    (hf : FrobeniusFunction f) (hg : (translateRep hf.finite).Geometric)
    (h : ∀ᶠ v : FinPlace ℚ in cofinite, ∀ n : ℕ, 0 < n →
      P.char (aFrob K e v ^ n) = ι (f (v.aFrob ^ n))) :
    ∃ X : FRep (QpBar p) (AbsGal ℚ), X.Geometric ∧ X.Semisimple ∧ Satake ι X P ∧ X.char = f := by
  obtain ⟨I, _, X, u, t, hem⟩ := Reverse.packet hf.finite hf.central
    (semisimple hf h) hg.isContinuous
  let Q (i : I) := aut K e ι (X i)
  have hx (i) := Weak.lift K e ι (hg.of_subquotient (hem i).isSubquotient)
  have hs (i) : (Q i).Simple := (hx i).simple_iff.mpr (t.simple i)
  have hr (i) : Satake ι (X i) (Q i) := (hx i).satake
  have hi : Function.Injective Q := by
    intro i j hij
    by_contra ne
    exact t.distinct ne ((hr i).left_unique (hij.symm ▸ hr j) (t.cont i) (t.cont j)
      (t.simple i).semisimple (t.simple j).semisimple)
  obtain ⟨eq, coeff⟩ := reconstruct P Q (fun i => ι (u i)) hs hi (by
    filter_upwards [h, eventually_all.mpr fun i => (hr i).trace_arithmetic] with v hv he
    simpa only [pow_one, t.expansion, map_sum, map_mul, he, FRep.aFrobTrace] using hv 1 one_pos)
  -- Repeat each entry with the now known multiplicity.
  classical
  let J := (i : I) × Fin ((Q i).mult P)
  have eqP : P = ∑ j : J, Q j.1 := by
    simpa [J, Fintype.sum_sigma] using eq
  have eqf : f = ∑ j : J, (X j.1).char := by
    have ui (i) : u i = (Q i).mult P := ι.injective (by rw [map_natCast, coeff])
    funext x
    simp [J, Fintype.sum_sigma, Finset.sum_apply, t.expansion, ui]
  rw [eqP, eqf]
  refine Finset.sum_hom_rel
    (r := fun Q' f' => ∃ X : FRep _ _,
      X.Geometric ∧ X.Semisimple ∧ Satake ι X Q' ∧ X.char = f')
    ⟨_, FRep.geometric_zero, FRep.semisimple_zero, Satake.zero .., FRep.char_zero⟩ ?_
  rintro j _ _ ⟨Y, hy, hys, sy, rfl⟩
  exact ⟨_, (hx j.1).geometric.prod hy,
    (t.simple j.1).semisimple.prod hys, (hr j.1).prod sy, FRep.char_prod ..⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
