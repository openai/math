module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BD
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Complex embeddings of the de Rham period field

Chosen undoing a specified embedding on algebraic numbers,
with room to extend partial isomorphisms to automorphisms.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local Cardinal

variable {F E : Type} [Field F] [Field E]

def Room (f : F →+* ℂ) : Prop :=
  letI := f.toAlgebra
  Algebra.trdeg F ℂ = 𝔠

namespace Room

private lemma bound (F E : Type) [Field F] [Field E] [Algebra F E] (h : #E ≤ 𝔠) :
    Algebra.trdeg F E ≤ 𝔠 := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  rw [← hs.cardinalMk_eq_trdeg]
  exact (mk_subtype_le _).trans h

lemma comp {f : F →+* ℂ} (hf : Room f) (g : E →+* F) :
    Room (f.comp g) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (f.comp g).toAlgebra
  have : IsScalarTower E F ℂ := .of_algebraMap_eq fun _ => (by rfl)
  refine (bound E ℂ mk_complex.le).antisymm ?_
  change Algebra.trdeg F ℂ = 𝔠 at hf
  rw [← trdeg_add_eq E F,hf]
  exact le_add_self

lemma of_small (h : #F < 𝔠) (f : F →+* ℂ) : Room f := by
  let := f.toAlgebra
  refine (bound F ℂ mk_complex.le).antisymm ?_
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F ℂ
  have le := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs
  rwa [hs.cardinalMk_eq_trdeg,mk_complex,le_max_iff,
    or_iff_left aleph0_lt_continuum.not_ge,le_max_iff,or_iff_right h.not_ge] at le

lemma of_mv {f : F →+* ℂ} (g : MvPolynomial ℂ F →+* ℂ) (hg : Function.Injective g)
    (h : g.comp MvPolynomial.C = f) : Room f := by
  let := f.toAlgebra
  let ι : MvPolynomial ℂ F →ₐ[F] ℂ := { g with commutes' := DFunLike.congr_fun h }
  refine (bound F ℂ mk_complex.le).antisymm ?_
  have := trdeg_le_of_injective ι hg
  rwa [MvPolynomial.trdeg_of_isDomain,mk_complex,lift_id] at this

lemma extend {f : F →+* ℂ} (hf : Room f) (g : F →+* E) (he : #E ≤ 𝔠) :
    ∃ i : E →+* ℂ, Room i ∧ ∀ x, i (g x) = f x := by
  let R := MvPolynomial ℂ E
  let k := algebraMap R (FractionRing R)
  let l := k.comp MvPolynomial.C
  let := (l.comp g).toAlgebra
  let := f.toAlgebra
  change Algebra.trdeg F ℂ = 𝔠 at hf
  obtain ⟨j⟩ : Nonempty (FractionRing R →ₐ[F] ℂ) := by
    apply Fields.algHom_trdeg
    rw [lift_id,lift_id,hf]
    apply bound
    rw [mk_fractionRing,MvPolynomial.cardinalMk_eq_max,mk_complex]
    exact sup_le (sup_le he le_rfl) aleph0_le_continuum
  exact ⟨j.toRingHom.comp l,
    of_mv (j.toRingHom.comp k) (j.injective.comp (IsFractionRing.injective _ _)) rfl,
    j.commutes⟩

private lemma do_auto {D : Type} [Field D] [IsAlgClosed E] [IsAlgClosed D]
    [Algebra F E] [Algebra F D] (h : Algebra.trdeg F E = Algebra.trdeg F D) :
    ∃ e : E ≃+* D, ∀ x, e (algebraMap F E x) = algebraMap F D x := by
  obtain ⟨e⟩ := Fields.equiv_trdeg (F := F) (E := E) (D := D) (by simpa)
  exact ⟨e.toRingEquiv,e.commutes⟩

lemma conjugate {f g : F →+* ℂ} (hf : Room f) (hg : Room g) :
    ∃ e : ℂ ≃+* ℂ, ∀ x, e (f x) = g x := by
  exact @do_auto F ℂ _ _ ℂ _ _ _ f.toAlgebra g.toAlgebra (Eq.trans hf (Eq.symm hg))

lemma qbar : Room (algebraMap OAI.NumberTheory.Transcendence.qbar ℂ) :=
  of_small ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans_lt
    (max_lt (mk_le_aleph0.trans_lt aleph0_lt_continuum) aleph0_lt_continuum)) _

lemma std (p : ℕ) [Fact p.Prime] : Room (stdEmb p) := by
  obtain ⟨g,hg,h⟩ := exists_injective_mvPolynomial_stdEmb p
  exact of_mv g hg h

end Room

section
variable (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p)

private lemma exists_embed :
    ∃ f : BD p →+* ℂ, Room f ∧ ∀ x, f (algebraMap (Qpbar p) _ (ι x)) = x := by
  exact Room.qbar.extend ((algebraMap _ _).comp ι) (BD.card p)

/-- Embed the period field, undoing ι on algebraic numbers. -/
def pEmbed : BD p →+* ℂ := (exists_embed p ι).choose

lemma pEmbed_alg (x : qbar) :
    pEmbed p ι (algebraMap (Qpbar p) _ (ι x)) = (x : ℂ) :=
  (exists_embed p ι).choose_spec.2 x

lemma pEmbed_room : Room (pEmbed p ι) :=
  (exists_embed p ι).choose_spec.1

lemma pEmbed_std :
    ∃ e : ℂ ≃+* ℂ, ∀ x, e (stdEmb p x) = pEmbed p ι (algebraMap ℚ_[p] _ x) :=
  (Room.std p).conjugate ((pEmbed_room p ι).comp (algebraMap _ _))

lemma pEmbed_conjugate (ι' : qbar →+* Qpbar p)
    {R : Type} [CommRing R] [IsDomain R] (f g : R →+* BD p)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : ℂ ≃+* ℂ, ∀ x, e (pEmbed p ι (f x)) = pEmbed p ι' (g x) := by
  obtain ⟨e,h⟩ := ((pEmbed_room p ι).comp
    (IsFractionRing.lift (K := FractionRing R) hf)).conjugate
    ((pEmbed_room p ι').comp (IsFractionRing.lift hg))
  refine ⟨e, fun x => ?_⟩
  simpa only [RingHom.comp_apply, IsFractionRing.lift_algebraMap] using h (algebraMap _ _ x)

/-- The induced embedding of Qpbar. -/
@[expose] def pEmbedAlg : Qpbar p →+* ℂ :=
  (pEmbed p ι).comp (algebraMap _ _)

lemma pEmbedAlg_apply (x) :
    pEmbedAlg p ι x = pEmbed p ι (algebraMap (Qpbar p) _ x) := rfl

@[simp]
lemma pEmbedAlg_ι (x : qbar) :
    pEmbedAlg p ι (ι x) = (x : ℂ) :=
  pEmbed_alg p ι x

end

/-! Convenience: number fields in BD via ι. For the corresponding
completion `localField`, use `algebraMap`. -/

variable {p : ℕ} [Fact p.Prime]
variable (K : IntermediateField ℚ ℂ)

lemma BD.act_local (ι : qbar →+* Qpbar p) (g : localGal K ι) (x : localField K ι) :
    BD.act (g : GQp p) (algebraMap (localField K ι) _ x) =
      algebraMap (localField K ι) _ x := by
  change BD.act _ (algebraMap (Qpbar p) _ (x : Qpbar p)) = _
  rw [BD.act_alg, (mem_localField K ι).mp x.prop g g.prop]
  rfl

variable [NumberField K] (ι : qbar →+* Qpbar p)

@[expose] def toBD : K →+* BD p :=
  (algebraMap _ _).comp (emb K ι)

lemma toBD_apply (x : K) :
    toBD K ι x = algebraMap (Qpbar p) _ (emb K ι x) := rfl

lemma local_toBD (x : K) :
    algebraMap (localField K ι) (BD p) (toLocal K ι x) = toBD K ι x :=
  by rfl

@[simp]
lemma pEmbed_toBD (x : K) : pEmbed p ι (toBD K ι x) = (x : ℂ) :=
  pEmbed_alg p ι (inclQbar K x)

lemma pEmbedAlg_emb (x : K) : pEmbedAlg p ι (emb K ι x) = (x : ℂ) :=
  pEmbed_toBD K ι x

lemma toBD_pre (σ : GK K) :
    toBD K (ι.comp σ.val.toRingHom) = toBD K ι := by
  apply RingHom.ext
  intro x
  simp only [toBD_apply,emb_apply,RingHom.comp_apply]
  change algebraMap _ _ (ι (σ.val _)) = _
  rw [(mem_GK K).mp σ.prop (inclQbar K x) x.prop]

lemma toBD_post (g : GQp p) (x : K) :
    toBD K (g.toRingHom.comp ι) x = BD.act g (toBD K ι x) := by
  rw [toBD_apply,toBD_apply,BD.act_alg]
  rfl

end

end OAI.NumberTheory.Transcendence.Deep
