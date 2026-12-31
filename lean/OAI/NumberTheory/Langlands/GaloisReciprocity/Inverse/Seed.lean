module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Enlarge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recorded
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.Lines
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.PlacesRational

import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recognize
import OAI.NumberTheory.Langlands.ParamRoots

/-! # Rational seed

Combine recognition with enlargement to fit the input of
the recording procedure. Also transport from one tower to all towers.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
open GlobalLanglandsGroup _root_.Filter Canvas _root_.NumberField

variable [PeriodRings] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

/-- Rational unitary inverse assertion at a fixed position on one group. -/
def Seed : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {P : Param (ZF K (.id ℚ))}, P.LAlg → P.Unitary → AutImage ι P

/-- Compact part of the chosen arithmetic Frobenius lift in the tower. -/
@[expose] def clock (p : Nat.Primes) : K :=
  (aFrob K (.id ℚ) (FinPlace.ratEquiv.symm p)).2.val

omit [PeriodRings] in
lemma clock_at (v : FinPlace ℚ) : clock K v.p = (aFrob K (.id ℚ) v).2.val := by
  change (aFrob K (.id ℚ) (FinPlace.ratEquiv.symm (FinPlace.ratEquiv v))).2.val = _
  rw [Equiv.symm_apply_apply]

variable {K}

theorem seed [GeoAPI] [PNT.FrobeniusDensity] [ArchAPI K] [TimeAPI K]
    [LocSM1 K] [Weak K] [SatakeAPI K] [LiftAPI K]
    [Stabilizers K] [FullLocal K] [FullLocalBasic K]
    {v : InfinitePlace ℚ} (X : Prolong K (.id ℚ) v)
    (hloc : locInf K (.id ℚ) v = X.locInf)
    (H : OpenSubgroup K) (hi : H.toSubgroup.index = 2)
    (c : H →ₜ* ℂ) (hn : ∀ g, ‖c g‖ = 1)
    (hj : (X.locInf (LocalWeil.j _)).2.val ∉ H)
    (hm : ∀ z, (X.locInf (LocalWeil.ofComplex _ z)).2.val ∈ H)
    (hc : ∀ z, c ⟨_, hm z⟩ = (z : ℂ) / star (z : ℂ))
    (hr : ∀ (τ : URep K) (n : ℕ) (m : Fin n → ℤ),
      Sung (H := H.toSubgroup) τ c m → Recorded τ (clock K)) :
    Seed K := by
  intro p _ ι P ha hu
  by_cases hp : P = 0
  · subst P; exact AutImage.zero
  have ht := (ha.hasRadial (w := 0) (by simpa)).timeTrivial_zero
  obtain ⟨T, τ, n, m, hpt, hchar, hS⟩ :=
    enlarge X hloc H hi c hn hj hm hc P (P.dim_pos_iff.mpr hp) ha hu ht
  obtain ⟨f, hf, hg, h⟩ := hr τ n m hS ι
  suffices hi : AutImage ι T from hi.of_le hpt
  obtain ⟨Y, hy, -, hys, -⟩ := recognize_powers (P := T) (ι := ι) hf hg (by
    filter_upwards [h] with v hv n _
    rw [hchar, ← hv, clock_at]
    simp)
  exact ⟨Y, hy, hys⟩

/-- Transport the unitary inverse assertion via P6 isobars
(their attached local families are tower independent). -/
theorem Seed.backward [HasCoeff K] [ParamCorr K]
    (h : Seed K) (L : Type) [Group L] [TopologicalSpace L] [GalCompact L]
    [HasLoc L] [HasCoeff L] [ParamCorr L] [Corr L] :
    BackwardZero L where
  autImage := by
    intro e p _ ι P ha hu
    obtain ⟨I, rfl⟩ := Isobar.exists_globalParam hu
    let Q := I.globalParam K (.id ℚ)
    have fam : Q.locFamily = (I.globalParam L e).locFamily :=
      (ParamCorr.params K _ I).symm.trans (ParamCorr.params L e I)
    have ai : Q.locInf = (I.globalParam L e).locInf :=
      congrArg (fun f : ParamFamily.Actual ℚ => f.infinite) fam
    have qa : Q.LAlg := by unfold Param.LAlg Param.archWeights; rw [ai]; exact ha
    obtain ⟨X, hx, hs⟩ := h ι qa (I.unitary ..)
    refine ⟨X, hx, ?_⟩
    filter_upwards [hs] with v hv
    have fin : Q.locFin = (I.globalParam L e).locFin := congrArg (fun f : ParamFamily.Actual ℚ => f.finite) fam
    rw [← hv, Param.gFrobRoots, Param.gFrobRoots, gFrob_eq, gFrob_eq, ← Param.roots_comp, ← Param.roots_comp]
    exact congrArg (fun R : Param _ => R.roots _) (congrFun fin.symm v)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
