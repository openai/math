module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Bands
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Seed
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Prescribed shape -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open Langlands

open _root_.NumberField Langlands.GlobalLanglandsGroup

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {q : Nat.Primes} {n : ℕ}

structure Shape (q : Nat.Primes) (n : ℕ) (P : Param (ZF K e)) : Prop where
  fin (v : FinPlace F) : v.p = q → P.locFin v = Param.sp 1 n
  arch (σ : F →+* ℂ) : P.archWeights σ = bands n

namespace Shape

variable {P : Param (ZF K e)} (h : Shape q n P)
include h

lemma simple : P.Simple := by
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := F) q
  apply P.simple_of_comp (locFin K e v)
  rw [← Param.locFin, h.fin _ hv]
  simp

lemma dim : P.dim = n+1 := by
  obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := F) q
  rw [← P.dim_comp (locFin K e v), ← Param.locFin, h.fin _ hv]
  simp

lemma alg : P.LAlg := by
  intro σ
  rw [h.arch]
  intro _ hm
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hm
  exact ⟨a, by simp⟩

variable [ArchAPI K]

lemma unit : P.Unitary := by
  rw [Param.unitary_iff_arch P (Classical.ofNonempty), h.arch]
  intro _ hm
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hm
  rfl

lemma baseChange [LocMackey K] {E : Type} [Field E] [NumberField E]
    {f : ClosureHom ℚ E} (a : MotionArc K e f) :
    Shape q n (P.comp a.map) where
  fin v hv := by
    let b : LocalMaps a.f.base := default
    have eq : P.locFamily.finite (v.restrict a.f.base) = _ :=
      h.fin _ ((v.p_restrict _).trans hv)
    change (P.comp a.map).locFamily.finite v = _
    rw [Param.locFamily_arc a b]
    simp [ParamFamily.bc, -Param.locFamily_finite, eq, LocalMaps.mapFin]
  arch σ := by rw [Param.archWeights_res, h.arch]

omit h in
lemma taller (h : Shape q 1 P) (n : ℕ) : Shape q n (grow P n) where
  fin v hv := by
    rw [Param.locFin, grow_comp h.unit, ← Param.locFin, h.fin _ hv, grow_sp]
  arch σ := by
    unfold Param.archWeights archWeightsOf Param.locInf
    rw [grow_comp h.unit]
    exact weights_grow (h.unit.comp _) (h.arch σ) n

end Shape

lemma real_absDegree (w : InfinitePlace ℚ) : absDegree w.Comp = 1 :=
  w.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨w, IsTotallyReal.isReal w⟩)

variable (K e q n) in
lemma exists_shape [HasCoeff K] [ParamCorr K] [LocMackey K] [ArchAPI K]
    (st : Seed) : ∃ P : Param (ZF K e), Shape q n P := by
  let v := FinPlace.ratEquiv.symm q
  obtain ⟨π, hf, ha⟩ := st v
  rw [ParamCorr.cusp K (.id ℚ)] at hf ha
  let a : MotionArc K (.id ℚ) e := .incl K e rfl
  suffices h : Shape q 1 (coeff K (.id ℚ) π).toParam by
    exact ⟨_, (h.taller n).baseChange a⟩
  constructor
  · intro x hx
    have : x = v := FinPlace.ratEquiv.injective <| by simp [v,hx]
    exact this ▸ hf
  · intro σ
    let w : InfinitePlace ℚ := default
    have hw := real_absDegree w
    rw [Subsingleton.elim σ ((archEmb w.Comp).comp (algebraMap ℚ _)),
      Param.archWeights_comp _ w _ (isometry_archEmb _),
      ← Param.locFamily_infinite, ha, bands_one]
    exact Param.weights_param_archEmb hw.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
