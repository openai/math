module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.LField.Closure
public import OAI.NumberTheory.Langlands.PadicLocalField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import OAI.NumberTheory.Langlands.LFieldGroup
import OAI.NumberTheory.Langlands.LocalPiece.Components
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict

/-! # Totally real globalization of Galois extensions of p-adics -/

namespace OAI.NumberTheory.Langlands.GField

open Langlands

open _root_.NumberField

private lemma totallyReal (K : GField) (i : K →+* ℝ) : IsTotallyReal K := by
  have g : (algebraMap ℚ K).IsGalois := (RingHom.isGalois_algebraMap _ _).mpr inferInstance
  refine ⟨fun w => InfinitePlace.isReal_iff.mpr ?_⟩
  obtain ⟨s,hs⟩ := g.exists_pre (Complex.ofRealHom.comp i) w.embedding (Subsingleton.elim ..)
  ext x
  change (starRingEnd ℂ) (w.embedding x) = _
  rw [← hs]
  simp

variable {I : Type} [Finite I] (p : I → ℕ) [∀ i, Fact (p i).Prime]

/-- Simultaneous globalization at distinct primes. -/
public lemma globalize (hp : Function.Injective p)
    (α : ∀ i, ClosureHom ℚ ℚ_[p i])
    (U : ∀ i, OpenSubgroup (AbsGal ℚ_[p i])) (hu : ∀ i, (U i).toSubgroup.Normal) :
    ∃ K : GField, IsTotallyReal K ∧ ∀ i σ, (α i).galMap σ ∈ K.U ↔ σ ∈ U i := by
  let x : Option I → LocalPiece ℚ := fun
    | none => .totalReal
    | some i => .padic (p i) (α i) (U i) (hu i)
  choose v ev hv using fun i => LocalPiece.place_padic (p i) (α i) (U i) (hu i)
  have inj : Function.Injective fun i => (x i).place := by
    have ex (i) : (x none).place ≠ (x (some i)).place :=
      fun h => LocalPiece.place_totalReal _ (h.trans (ev i))
    rintro (_|i) (_|j) e
    · rfl
    · exact (ex _ e).elim
    · exact (ex _ e.symm).elim
    · have e' : v i = v j := Place.finite.inj ((ev i).symm.trans (e.trans (ev j)))
      exact congrArg some (hp (by rw [← hv i, ← hv j, e']))
  obtain ⟨V, hv', h⟩ := LocalPiece.globalize x inj
  let K := fixed V hv'
  have e : K.U = V := U_fixed ..
  refine ⟨K, ?_, fun i σ => ?_⟩
  · have le : (x none).f.range ≤ K.base.range := by
      rintro _ ⟨σ, rfl⟩
      change (x none).f.galMap σ ∈ K.U
      rw [e]
      exact (h none σ).mpr trivial
    obtain ⟨a,-⟩ := K.base.exists_factor K.base.finite (x none).f le
    exact totallyReal K a.base
  · rw [e]
    exact h (some i) σ

public lemma globalizeSingle {q : ℕ} [Fact q.Prime] (α : ClosureHom ℚ ℚ_[q])
    (U : OpenSubgroup (AbsGal ℚ_[q])) (hu : U.toSubgroup.Normal) :
    ∃ K : GField, IsTotallyReal K ∧ ∀ σ, α.galMap σ ∈ K.U ↔ σ ∈ U := by
  obtain ⟨K,hk,h⟩ := globalize (fun _ : Unit => q) (fun _ _ _ => rfl)
    (fun _ => α) (fun _ => U) (fun _ => hu)
  exact ⟨K,hk,h ()⟩

/-- Single place, without archimedean condition, as extension. -/
public lemma globalizeAbove (F : GField) {q : ℕ} [Fact q.Prime] (α : ClosureHom ℚ ℚ_[q])
    (U : OpenSubgroup (AbsGal ℚ_[q])) (hu : U.toSubgroup.Normal)
    (hf : ∀ σ ∈ U, α.galMap σ ∈ F.U) :
    ∃ K ≥ F, ∀ σ, α.galMap σ ∈ K.U ↔ σ ∈ U := by
  obtain ⟨K,_,h⟩ := globalizeSingle α U hu
  refine ⟨F ⊔ K, le_sup_left, fun σ => ?_⟩
  rw [toLField_sup, LField.U_sup]
  exact ⟨fun ht => (h σ).mp ht.2, fun ht => ⟨hf σ ht, (h σ).mpr ht⟩⟩

end OAI.NumberTheory.Langlands.GField
