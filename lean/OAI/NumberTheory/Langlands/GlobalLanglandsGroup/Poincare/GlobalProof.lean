module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Cuspidal
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.SpectralForm
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Proof of pu:globalization

Projecting Poincaré series gives database probes for the finite-place detector
and more. We extract supercuspidals from equivariant families after projection,
using a consequence of Hilbert-space factorization and smooth irreducibility.

`globalization_of_inputs` collects the prerequisites for the globalization
lemma. The final theorem is to supply these in another module.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Langlands

open Langlands.BZ _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (F) in
structure Decomp : Prop where
  finite (n : ℕ) [NeZero n] : IsFiniteMeasure (MGL.autoMeasure n F)
  pos (n : ℕ) [NeZero n] : (MGL.autoMeasure n F).IsOpenPosMeasure
  frame (n : ℕ) [NeZero n] : Nonempty (Frame F n)

variable (F) in
structure GlobalInputs : Prop extends Decomp F where
  rad : RadLaws F
  ratFinite (n : ℕ) [NeZero n] : RatFinite F n
  modulus (x) : IdeleClass.modulus F (IdeleClass.mk F x) = Idele.modulus F x
  tw {n : ℕ} [NeZero n] (π : UCusp F n) (η : HeckeChar F) (hu : η.IsUnitary) :
    (π.rep.twist (η.comp (MGL.classDet n F))).IsIso (π.twist η hu).rep
  factor {n : ℕ} [NeZero n] (π : UCusp F n) (v : Place F) {x : π.rep} (hx : x ≠ 0) :
    ∃ p : π.rep →L[ℂ] (π.loc v).rep,
      (∀ g y, p (π.rep.ρ (MGL.single v g) y) = (π.loc v).rep.ρ g (p y)) ∧ p x ≠ 0
  sm {n : ℕ} [NeZero n] (v : FinPlace F) (π : HilbDual (MGL n v.Comp)) :
    π.rep.sm.Irred
  basic (v : FinPlace F) : BasicTheory v.Comp
  central (v : FinPlace F) (σ : UPCusp v.Comp) : HasCentral σ.rep σ.central
  central_unitary (v : FinPlace F) (σ : UPCusp v.Comp) : σ.central.IsUnitary

lemma class_of_map {K : Type} [NontriviallyNormedField K]
    {σ : SmRep (MGL n K)} (hσ : σ.Irred)
    {π : HilbDual (MGL n K)} (hπ : π.rep.sm.Irred)
    (f : σ →ₗ[ℂ] π.rep) (hf : ∀ g z, f (σ.ρ g z) = π.rep.ρ g (f z))
    {z} (hz : f z ≠ 0) :
    π.toIrr = Irr.ofRep σ := by
  let F : σ.Hom π.rep.sm := {
    toLinearMap := f.codRestrict π.rep.smSub fun x ↦
      (σ.smooth x).mono fun g h ↦ (hf _ _).symm.trans (congrArg f h)
    comm' g x := Subtype.ext (hf g x)
  }
  have hne : F ≠ 0 := by
    intro h
    exact hz (congrArg π.rep.smVal (DFunLike.congr_fun h z))
  exact Irr.ofRep_congr (hσ.isIso hπ hne).symm

variable {T : Finset (FinPlace F)} {χ : HeckeChar F}
  {φ : MGL n (Adele F) → ℂ} (P : Projection T χ φ)

lemma Projection.central (hf : Form T χ φ) : P.π.central = χ := by
  have h : χ.onIdele = P.π.base.central := by
    ext t
    symm
    apply P.π.base.central_eq P.ne_zero
    rw [← P.right hf, funext (hf.center t)]
    exact P.smul hf _
  apply HeckeChar.onIdele_injective
  rw [h]
  exact Classical.epsilon_spec (show ∃ ψ : HeckeChar F, ψ.onIdele = P.π.base.central from ⟨χ,h⟩)

variable (H : GlobalInputs F)

section

variable [NeZero n]

include H

lemma Projection.spherical (hf : Form T χ φ) (v : FinPlace F) (hv : v ∉ T) :
    (P.π.loc v.toPlace).Spherical := by
  obtain ⟨p, hp, hn⟩ := H.factor _ v.toPlace P.ne_zero
  intro e
  apply hn
  change _ ∈ (⊥ : Submodule ℂ (P.π.loc v.toPlace).rep)
  rw [← e]
  intro k hk
  rw [← hp, ← P.right hf, funext (hf.spherical _ hv k hk)]

lemma Projection.prescribed (v : FinPlace F) (σ : SmRep (MGL n v.Comp))
    (hσ : σ.Irred) (hfam : InFamily T χ v σ φ) :
    (P.π.loc v.toPlace).toIrr = Irr.ofRep σ := by
  obtain ⟨p, hp, hn⟩ := H.factor _ v.toPlace P.ne_zero
  obtain ⟨f, hf, hright, z, hz⟩ := hfam
  let L : σ →ₗ[ℂ] (P.π.loc v.toPlace).rep := {
    toFun x := p (P.proj (f x))
    map_add' x y := by rw [map_add, P.add (hf x) (hf y), map_add]
    map_smul' c x := by rw [map_smul, P.smul (hf x), map_smul, RingHom.id_apply]
  }
  apply class_of_map hσ (H.sm _ _) L _ (z := z)
  · change p (P.proj (f z)) ≠ 0
    rwa [hz]
  · intro g x
    change p (P.proj (f (σ.ρ g x))) = (P.π.loc v.toPlace).rep.ρ g (p (P.proj (f x)))
    rw [funext (hright g x), P.right (hf x), hp]

end

include H

lemma exists_localTest (v : FinPlace F) (σ : UPCusp v.Comp)
    (h : σ.central = χ.localComponent v.toPlace) (hr : σ.rank = n) :
    Nonempty (LocalTest χ v (σ.repAt hr)) := by
  subst n
  have := H.basic v
  obtain ⟨x, hx⟩ := exists_ne (0 : σ.rep)
  obtain ⟨l, hl⟩ := SmRep.exists_dual hx
  refine ⟨{
    central := by rw [← h]; exact H.central _ _
    eval := σ.rep.eval l
    compact := fun y ↦ ?_
    test := x
    nz := hl.symm ▸ one_ne_zero
  }⟩
  obtain ⟨C, hC, hf⟩ := BasicTheory.cuspidal_compact σ.cuspidal l y
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨a,c,hc,rfl⟩ := hf g hg
  exact ⟨a⁻¹, by rwa [map_inv, inv_mul_cancel_left]⟩

theorem multi [NeZero n] (hT : T.Nonempty)
    (σ : ∀ v : T, UPCusp v.val.Comp) (hr : ∀ v, (σ v).rank = n)
    (h : Promise T χ) (hc : ∀ v : T, (σ v).central = χ.localComponent v.val.toPlace) :
    ∃ π : UCusp F n, π.central = χ ∧
      (∀ v : T, (π.loc v.val.toPlace).toIrr = (σ v).toIrr) ∧
      (∀ v ∉ T, (π.loc v.toPlace).Spherical) := by
  have := H.finite n
  have := H.pos n
  obtain ⟨φ, hn, hf, hfam⟩ := exists_form
    (fun v ↦ (exists_localTest H _ (σ v) (hc v) (hr v)).some) (H.ratFinite n) h
  have hcusp : MGL.IsCuspidal φ := by
    obtain ⟨v,hv⟩ := hT
    exact (hfam ⟨v,hv⟩).isCuspidal H.rad ((cuspidal_repAt _ _).mpr (σ _).cuspidal)
  obtain ⟨Q⟩ := exists_projection H.modulus H.tw (H.frame n).some h.unitary hf hcusp hn
  refine ⟨Q.π, Q.central hf, fun v ↦ ?_, Q.spherical H hf⟩
  rw [Q.prescribed H _ _ ((σ v).irred_repAt (hr v)) (hfam v), Irr.ofRep_repAt]

theorem single (he : CharacterExtension F) (v : FinPlace F) (σ : UPCusp v.Comp) :
    ∃ π : UCusp F σ.rank, (π.loc v.toPlace).toIrr = σ.toIrr ∧
      ∀ w : FinPlace F, w ≠ v → (π.loc w.toPlace).Spherical := by
  obtain ⟨ψ, hu, h, hw⟩ := he.single v _ (H.central_unitary v σ)
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  let T : Finset (FinPlace F) := {v}
  let w : T := ⟨v, Finset.mem_singleton_self _⟩
  have ew (u : T) : w = u := Subtype.ext (Finset.mem_singleton.mp u.property).symm
  let τ (u : T) : UPCusp u.val.Comp := ew u ▸ (σ : UPCusp w.val.Comp)
  have hp : Promise T ψ := ⟨hu, fun u h ↦ hw _ (mt Finset.mem_singleton.mpr h)⟩
  obtain ⟨π, _, hh, hh'⟩ := multi (n := σ.rank) H ⟨_, w.property⟩
    τ (fun u ↦ by rw [← ew u]) hp (fun u ↦ by rw [← ew u]; exact h.symm)
  exact ⟨π, hh w, fun u h ↦ hh' u (mt Finset.mem_singleton.mp h)⟩

variable (ha : ∀ (v : FinPlace F) (n : ℕ) [NeZero n],
  ∃ σ : UPCusp v.Comp, σ.rank = n ∧ σ.central = 1)
include ha

theorem test [NeZero n] (hT : T.Nonempty) :
    ∃ π : UCusp F n,
      (∀ v ∈ T, ∃ σ : UPCusp v.Comp, (π.loc v.toPlace).toIrr = σ.toIrr) ∧
      (∀ v ∉ T, (π.loc v.toPlace).Spherical) := by
  choose σ hr hc using fun v : T ↦ ha v.val n
  have hp : Promise T 1 := ⟨fun _ ↦ norm_one, fun v _ ↦ by simp⟩
  obtain ⟨π, _, hh, hh'⟩ := multi H hT σ hr hp (fun v ↦ hc v)
  exact ⟨π, fun v hv ↦ ⟨_, hh ⟨v,hv⟩⟩, hh'⟩

theorem globalization_of_inputs (he : CharacterExtension F) : Globalization F where
  single := single H he
  multi _ _ _ hT σ hr _ hu hc hw := multi H hT σ hr ⟨hu, hw⟩ hc
  test _ _ _ hT := test H ha hT
  nonempty n _ := by
    obtain ⟨v⟩ : Nonempty (FinPlace F) := inferInstance
    obtain ⟨π, _⟩ := test (n := n) H ha (Finset.singleton_nonempty v)
    exact ⟨π⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
