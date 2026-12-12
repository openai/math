module

public import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # A hypothesis for realization systems with an archimedean embedding -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

/-- `s` takes values in `K`. -/
def LandsIn {k : Type*} [NonAssocSemiring k] (s : k →+* ℂ)
    (K : IntermediateField ℚ ℂ) : Prop := ∀ x, s x ∈ K

namespace LandsIn

variable {k l : Type*} [NonAssocSemiring k] [NonAssocSemiring l] {s s' : k →+* ℂ}
  {K L : IntermediateField ℚ ℂ} (h : LandsIn s K)

include h

lemma mem (x : k) : s x ∈ K := h x

noncomputable def lift : k →+* K := s.codRestrict K h

@[simp] lemma coe_lift (x : k) : (h.lift x : ℂ) = s x := rfl

lemma comp_lift : (algebraMap K ℂ).comp h.lift = s := rfl

lemma eq_lift {u : k →+* K} (hu : (algebraMap K ℂ).comp u = s) : u = h.lift :=
  RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun hu x)

lemma mono (hKL : K ≤ L) : LandsIn s L :=
  fun x => hKL (h x)

lemma congr (e : s = s') : LandsIn s' K := e ▸ h

lemma comp (f : l →+* k) : LandsIn (s.comp f) K :=
  fun x => h (f x)

lemma map (σ : ℂ →ₐ[ℚ] ℂ) : LandsIn (σ.toRingHom.comp s) (K.map σ) :=
  fun x => ⟨s x, h x, rfl⟩

omit h

lemma top : LandsIn s ⊤ := fun _ => trivial

lemma val : LandsIn (algebraMap K ℂ) K := fun x => x.property

lemma of_lift (u : k →+* K) (hu : (algebraMap K ℂ).comp u = s) : LandsIn s K :=
  (val.comp u).congr hu

lemma rat {s : ℚ →+* ℂ} : LandsIn s K :=
  of_lift (algebraMap ℚ K) (Subsingleton.elim ..)

lemma gal (h' : LandsIn s qbar) (σ : GK K) (hK : LandsIn s K) :
    σ.val.toAlgHom.toRingHom.comp h'.lift = h'.lift :=
  RingHom.ext fun x => (mem_GK K).mp σ.2 _ (hK.mem x)

lemma qbar_of_nf [NumberField K] (h' : LandsIn s K) : LandsIn s qbar :=
  h'.mono (nf_le_qbar K)

lemma qbar_conj (h' : LandsIn s qbar) (σ : Gal(ℂ/ℚ)) :
    LandsIn (σ.toAlgHom.toRingHom.comp s) qbar := by
  intro x
  change σ (h'.lift x : ℂ) ∈ qbar
  rw [← coe_galRes]
  exact Subtype.property _

section

variable {k : Type*} [Field k] [Algebra ℚ k] {s : k →+* ℂ}

lemma qbar_of_alg [Algebra.IsAlgebraic ℚ k] : LandsIn s qbar :=
  fun x => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom s.toRatAlgHom)

lemma isAlgebraic (h : LandsIn s qbar) : Algebra.IsAlgebraic ℚ k where
  isAlgebraic x := (isAlgebraic_algHom_iff s.toRatAlgHom s.toRatAlgHom.injective).mp
    (mem_algebraicClosure_iff.mp (h.mem x))

end

end LandsIn
end OAI.NumberTheory.Transcendence.MumfordTate
