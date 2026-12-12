module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleCard
public import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.FiniteRange
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Bounding generic rank

Color geometric points to separate fibers.
This builds on the proof of the return bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def Colors (f : A →+* B) (D : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F],
    ∃ c : (B →+* F) → Fin D, ∀ x y, x.comp f = y.comp f → c x = c y → x = y

namespace Colors

variable {D d : ℕ}

lemma comp {f : A →+* B} {g : B →+* C} (h : Colors f D) (k : Colors g d) :
    Colors (g.comp f) (D*d) := by
  intro F _ _
  obtain ⟨c,hc⟩ := h F
  obtain ⟨b,hb⟩ := k F
  refine ⟨fun x => finProdFinEquiv (c (x.comp g), b x), fun x y e v => ?_⟩
  obtain ⟨r,s⟩ := Prod.mk.inj (finProdFinEquiv.injective v)
  exact hb x y (hc _ _ e r) s

section
variable [Algebra A B]

lemma of_card (h : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra A F],
    Finite (B →ₐ[A] F) ∧ Nat.card (B →ₐ[A] F) ≤ D) :
    Colors (algebraMap A B) D := by
  intro F _ _
  have single (a : A →+* F) : Nonempty ({x : B →+* F // x.comp (algebraMap A B) = a} ↪ Fin D) := by
    let := a.toAlgebra
    obtain ⟨_, le⟩ := h F
    refine ⟨Function.Embedding.trans ?_
      ((Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb le))⟩
    exact ⟨fun x => ⟨x.val, RingHom.congr_fun x.property⟩,
      fun _ _ e => Subtype.ext (congrArg AlgHom.toRingHom e)⟩
  let b a := (single a).some
  refine ⟨fun x => b _ ⟨x,rfl⟩, fun x y e v => ?_⟩
  have ha {a} (ea : y.comp (algebraMap A B) = a) :
      b _ ⟨y,rfl⟩ = b a ⟨y,ea⟩ := by subst a; rfl
  exact congrArg Subtype.val ((b _).injective (v.trans (ha e.symm)))

variable [Algebra.Etale A B]

lemma exists_colors (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    ∃ D, Colors (algebraMap A B) D := by
  obtain ⟨D,h⟩ := bounded_fibers A (B := B)
  exact ⟨D, of_card (fun F _ _ _ => h F)⟩

variable [IsDomain A]

lemma of_finite [Module.Finite A B] (le : Module.finrank A B ≤ D) :
    Colors (algebraMap A B) D := by
  refine of_card ?_
  obtain ⟨_,h⟩ := bounded_fibers A (B := B)
  exact fun F _ _ _ => ⟨(h F).1, (etale_card ..).trans_le le⟩

open scoped TensorProduct in
lemma rank_le (h : Colors (algebraMap A B) D) : Module.rank A B ≤ D := by
  let F := AlgebraicClosure (FractionRing A)
  obtain ⟨c,hc⟩ := h F
  have inj : Function.Injective (fun x : B →ₐ[A] F => c x.toRingHom) :=
    fun x y e => AlgHom.coe_ringHom_injective
      (hc _ _ (x.comp_algebraMap.trans y.comp_algebraMap.symm) e)
  have : Module.Finite F (F ⊗[A] B) := .of_quasiFinite
  have : FaithfulSMul A F := .trans A (FractionRing A) F
  rw [← (TensorProduct.isBaseChange A B F).rank_eq, ← Module.finrank_eq_rank,
    ← etale_card F _ F, ← Nat.card_congr (AlgHom.liftEquiv A F B F), Nat.cast_le]
  simpa using Nat.card_le_card_of_injective _ inj

lemma bounds [Nontrivial B] (h : Colors (algebraMap A B) D) :
    0 < Module.finrank A B ∧ Module.finrank A B ≤ D :=
  ⟨Cardinal.toNat_pos.mpr ⟨rank_pos.ne', h.rank_le.trans_lt (by simp)⟩,
   (Cardinal.toNat_le_toNat h.rank_le (by simp)).trans (by simp)⟩

end

lemma exists_of_etale {f : A →+* B} (e : f.Etale) : ∃ D, Colors f D :=
  letI := f.toAlgebra
  have : Algebra.Etale A B := e
  exists_colors A B

end Colors

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
