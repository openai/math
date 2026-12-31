module

import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.ParamRoots
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Statements
public import OAI.NumberTheory.Langlands.HasseProof
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.Extensions.Multiset.Positive
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Final descent of alternating product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open _root_.Filter GlobalLanglandsGroup

variable {F E : Type} [Field F] [NumberField F] [Field E]
  {L : CoeffSystem F E} {σ : E →+* ℂ} {d : ℕ}
  [Cohomology] [FiniteDimensionality]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}

namespace CoeffSystem

open Extensions

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

variable {i j : ℕ}

lemma pair_roots (a : L.LocalResult σ d) (e : i+j=2*d)
    {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p) :
    ((L.system.dual.rep σ j ι).gFrobRoots v).map ι =
      (((L.system.rep σ i ι).gFrobRoots v).map ι).map
        (fun z => (v.q : ℂ)^d * z⁻¹) := by
  have r :
      ((L.system.dual.rep σ j ι).gFrobRoots v).map ι =
      (((L.system.rep σ i ι).roots v.gFrob⁻¹).map ι).map
        (fun z => (v.q : ℂ)^d * z) := by
    unfold FRep.gFrobRoots
    refine Multiset.eq_of_powerSum_eq_pos _ _ (by simp) ?_ ?_
    · simp [v.q_pos.ne']
    intro n hn
    rw [Multiset.powerSum_map_mul, Multiset.powerSum_map, Multiset.powerSum_map,
      FRep.powerSum_roots, FRep.powerSum_roots, a.pair ι M away i j e n hn,
      map_mul, map_pow, map_pow, map_natCast, inv_pow]
  rw [r, FRep.roots_inv, FRep.gFrobRoots]
  simp [Multiset.map_map]

lemma satake_pair [LocCompatible K] (a : L.LocalResult σ d)
    (cof : ∀ᶠ v in cofinite, Nonempty (L.GoodModel σ v)) (e : i+j=2*d)
    {f : ClosureHom ℚ F} {P : Param (ZF K f)}
    (h : Satake ι (L.system.rep σ i ι) (P.twist (-(i:ℂ)/2))) :
    Satake ι (L.system.dual.rep σ j ι) (P.dual.twist (-(j:ℂ)/2)) := by
  have away : ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ p := by
    rw [eventually_cofinite]
    exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset
      (fun _ hv => Subtype.ext (not_ne_iff.mp hv))
  filter_upwards [cof,away,h] with v M ha hv
  rw [pair_roots a e M.some ha, ← hv, Param.gFrobRoots_twist, Param.gFrobRoots_twist,
    Param.gFrobRoots, Param.roots_dual_eq, Param.roots_inv, Param.gFrobRoots,
    Multiset.map_map, Multiset.map_map]
  have q : (v.q : ℂ) = Complex.exp (Real.log v.q) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast v.q_pos), Complex.ofReal_natCast]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [q, ← Complex.exp_nat_mul, mul_inv, ← mul_assoc, ← Complex.exp_neg, ← Complex.exp_add,
      Complex.ofReal_neg]
  congr 2
  have h' : (i : ℂ) + j = 2*d := by exact_mod_cast e
  rw [show (d : ℂ) = (i+j)/2 from by rw [h']; ring]
  ring


variable [PeriodRings] [LocalWDData]

lemma poly_eq [LocalWDTheory]
    (a : L.LocalResult σ d) {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p) (m : ℕ)
    (hg : (L.system.rep σ m ι).Geometric) :
    L.system.poly σ m ι v = ((L.system.rep σ m ι).euler v.gFrob).map ι.toRingHom := by
  have hv : (L.system.rep σ m ι).Good v := ⟨away, a.unramified ι M away m⟩
  rw [System.poly, (hg.wd_unramified hv).euler, FRep.euler_eq,
    hg.wd_roots_frob_inv hv, FRep.euler_eq]
  rfl

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

variable [GeoAPI] [GlobalGeometric] [GlobalPure]
  [FiniteTransfer] [FinMatch K] [ArchMatch K] [Weak K] [ArchAPI K]
  [LiftAPI K] [SatakeAPI K] [ParameterRH K] [LocSM1 K] [LocCompatible K]
  [GlobalTrace] [HasCoeff K] [ParamCorr K] [Corr K] [IsobarSatake] [Uniqueness]

variable (K)
include K

theorem reflect_pair (a : L.LocalResult σ d)
    (cof : ∀ᶠ v in cofinite, Nonempty (L.GoodModel σ v)) :
    ∀ i j : ℕ, i+j=2*d → (L.system.dual.completion σ i ι).reflect (i+1) =
      (L.system.dual.completion σ j ι).reflect (d+1) := by
  intro i j e
  obtain ⟨P,h⟩ := Witness.exists_witness (L := L.system) (σ := σ) (ι := ι) (m := i)
    K (ClosureHom.of (algebraMap ℚ F))
  have Hi := (Witness.of_satake h.unitary.dual h.satake_dual).image.lambda
  have Hj := (Witness.of_satake h.unitary.dual (satake_pair a cof e h.satake)).image.lambda
  rw [completion, completion, data, data, Hi, Hj, MerUnits.reflect_translate,
    MerUnits.reflect_translate]

  push_cast
  have h' : (i : ℂ) + j = 2*d := by exact_mod_cast e
  rw [show (d : ℂ) = (i+j)/2 from by rw [h']; ring]
  ring_nf

theorem zetaFE (a : L.LocalResult σ d)
    (cof : ∀ᶠ v in cofinite, Nonempty (L.GoodModel σ v)) :
    L.system.ZetaFE σ d ι :=
  zetaFE_of (reflect_pair K a cof)

theorem zetaClaim [LocalWDTheory] (a : L.LocalResult σ d)
    (cof : ∀ᶠ v in cofinite, Nonempty (L.GoodModel σ v)) :
    L.ZetaClaim σ d ι where
  cofinite := cof
  fe := zetaFE K a cof
  good {v} M := by
    obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (v.p.val+1)
    have away : v.p.val ≠ l := Nat.ne_of_lt hl
    have : Fact l.Prime := ⟨hp⟩
    obtain ⟨κ⟩ : Nonempty (QpBar l ≃+* ℂ) := exists_padic_complex_equiv l
    have eq : (fun m => L.system.poly σ m ι v) =
        fun m => ((L.system.rep σ m κ).euler v.gFrob).map κ.toRingHom := by
      funext m
      obtain ⟨P,h⟩ := Witness.exists_witness (L := L.system) (σ := σ) (ι := ι) (m := m)
        K (ClosureHom.of (algebraMap ℚ F))
      rw [(h.compat (h.switch κ)).poly, poly_eq a M away m (geometric ..)]
    rw [eq]
    exact a.zeta κ M away
  unramified m {_} M away := a.unramified ι M away m

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
