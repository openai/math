module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.FieldMask
public import OAI.NumberTheory.Langlands.PlacesGalois
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Chords and infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands
open _root_.NumberField ComplexEmbedding

variable {F : Type} [Field F]

def Sun (g : AbsGal F) : Prop :=
  ∃ σ : AlgClosure F →+* ℂ, ComplexEmbedding.IsConj σ g

lemma Sun.conj {g : AbsGal F} (h : Sun g) (u : AbsGal F) : Sun (u * g * u⁻¹) := by
  obtain ⟨_, h⟩ := h
  rw [show u * g * u⁻¹ = (u⁻¹)⁻¹ * g * u⁻¹ by rw [inv_inv]]
  exact ⟨_, h.comp _⟩

lemma Sun.map {g : AbsGal F} (h : Sun g) {E : Type} [Field E]
    (f : ClosureHom E F) : Sun (f.galMap g) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ.comp f.bar, RingHom.ext fun x => by
    change star (σ (f.bar x)) = σ (f.bar (f.galMap g x))
    rw [f.bar_galMap, h.eq]⟩

lemma Sun.of_map {g : AbsGal F} {E : Type} [Field E]
    {f : ClosureHom E F} (hf : f.base.Finite) (h : Sun (f.galMap g)) : Sun g := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ.comp (f.barEquiv hf).symm.toRingHom, RingHom.ext fun x => by
    change star (σ ((f.barEquiv hf).symm x)) = σ ((f.barEquiv hf).symm (g x))
    obtain ⟨x, rfl⟩ := (f.bijective_bar hf).surjective x
    rw [← f.bar_galMap, f.barEquiv_symm_bar, f.barEquiv_symm_bar, h.eq]⟩

lemma Chord.sun [NumberField F] {e : ClosureHom ℚ F} {g : fieldMask e}
    (h : Chord g) : Sun (fieldMask.toAbs e g) :=
  Sun.of_map e.finite ((fieldMask.galMap_toAbs e g).symm ▸ show Sun (g : AbsGal ℚ) from h)

lemma Sun.place {g : AbsGal F} (h : Sun g) : ∃ v : InfinitePlace F, v.IsReal :=
  let ⟨_, h⟩ := h
  ⟨_, InfinitePlace.isReal_mk_iff.mpr h.isReal_comp⟩

lemma Sun.class_rat {g g' : AbsGal ℚ} (h : Sun g) (h' : Sun g') :
    ∃ u, u * g * u⁻¹ = g' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  obtain ⟨u, rfl⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) σ τ (Subsingleton.elim ..)
  exact ⟨u, (h.comp u.symm).ext h'⟩

variable [NumberField F]

lemma sun_galConj {v : InfinitePlace F} (hv : v.IsReal) :
    Sun (v.loc.galMap (AbsGal.archConj v.Comp)) := by
  have hd : absDegree v.Comp = 1 :=
    v.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨v, hv⟩)
  apply Sun.map
  exact ⟨(archAlgEquiv v.Comp).toRingHom,
    RingHom.ext fun x => (AbsGal.archAlgEquiv_archConj hd x).symm⟩

open Langlands.GlobalLanglandsGroup
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

def Dawn (k : K) : Prop :=
  GalCompact.gal K k = 1 ∨ Sun (GalCompact.gal K k)

lemma Dawn.conj {k : K} (h : Dawn k) (u) : Dawn (u * k * u⁻¹) := by
  rw [Dawn, map_mul, map_mul, map_inv]
  exact h.imp (fun he => by rw [he, mul_one, mul_inv_cancel]) (fun h => h.conj _)

lemma dawn_loc [HasLoc K] [LocCompatible K] (e : ClosureHom ℚ F)
    {v : InfinitePlace F} (hv : v.IsReal) (w : LocalWeil v.Comp) :
    Dawn ((locInf K e v w).2 : K) := by
  obtain ⟨g, hg⟩ := LocCompatible.gal_inf (K := K) e v v.loc (by rfl)
  let z := locInf K e v w
  have he : GalCompact.gal K z.2 = e.galMap (ZF.gal K e z) := (ZF.galMap_gal K e z).symm
  rw [Dawn, he, hg]
  rcases AbsGal.eq_one_or_archConj (LocalWeil.toGalois _ w) with h|h
  · simp [h]
  · rw [h]
    exact .inr (((sun_galConj hv).conj g).map e)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
