module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Scale

import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.AG.Space.PointValues
import Mathlib.RingTheory.WittVector.Complete

/-!
# Closed incidence predicates

If a vector is potentially in a lattice (i.e. belongs after scaling by a
power of p), testing membership is closed on perfect tests.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime]
  {A B : Type} [CommRing A] [CommRing B] [ZeroCast A p] [ZeroCast B p]
  [PerfectRing A p] [PerfectRing B p]

omit [ZeroCast A p] [PerfectRing A p] in
lemma mem_ideal {M : Lat p n A} {v : Vec p n A} {d : ℕ} (hv : scale d v ∈ M.sub) :
    ∃ I : Ideal A, ∀ {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p] (φ : A →+* B),
      mapVec φ v ∈ (M.map φ).sub ↔ I ≤ RingHom.ker φ := by
  let u : M.sub := ⟨_,hv⟩
  obtain ⟨r,s,t,hs⟩ := M.rank.toFiniteProjective.exists_dual_basis
  let c (ij : Fin r × Fin d) := (t ij.1 u).coeff ij.2.val
  refine ⟨Ideal.span (Set.range c),?_⟩
  intro B _ _ _ φ
  cases subsingleton_or_nontrivial B
  · have : Subsingleton (Ghost p B) := (algebraMap (WittVector p B) (Ghost p B)).codomain_trivial
    exact iff_of_true (Subsingleton.elim 0 (mapVec φ v) ▸ Submodule.zero_mem _)
      (fun _ _ => Subsingleton.elim _ _)
  have := ZeroCast.charP B p
  let f := WittVector.map (p:=p) φ
  let g := M.baseMap φ
  have gu : (g u).val = scale d (mapVec φ v) := mapVec_scale ..
  rw [Ideal.span_le,Set.range_subset_iff]
  constructor
  · rintro h ⟨i,j⟩
    obtain ⟨ℓ,e,-⟩ := M.isBC_baseMap φ (f.toSemilinearMap.comp (t i))
    have hdiv : f (t i u) ∈ Ideal.span {(p^d : WittVector p B)} := by
      have h' : g u = (p^d : WittVector p B) •
          (⟨_,h⟩ : (M.map φ).sub) := Subtype.ext (gu.trans (scale_nat ..))
      rw [← show ℓ (g u) = f (t i u) from e u,
        h',map_smul,smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
    exact (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero _ _).mp hdiv j j.isLt
  · intro he
    have hd (i) : (p^d : WittVector p B) ∣ f (t i u) := by
      rw [← Ideal.mem_span_singleton,WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
      exact fun j hj => he (i,⟨j,hj⟩)
    choose w hw using hd
    let z := ∑ i, w i • g (s i)
    have hz : (p^d : WittVector p B) • z = g u := calc
      _ = ∑ i, f (t i u) • g (s i) := by simp only [z,Finset.smul_sum,← mul_smul,hw]
      _ = _ := by
        simpa only [map_sum,map_smulₛₗ] using congrArg g (hs u)
    have : z.val = mapVec φ v := by
      apply (scale d).injective
      rw [← gu,← hz,scale_nat]
      rfl
    exact this ▸ z.property

lemma le_ideal {L M : Lat p n A} {d : ℕ} (h : shrinkBy d L ≤ M) :
    ∃ I : Ideal A, ∀ {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p] (φ : A →+* B),
      L.map φ ≤ M.map φ ↔ I ≤ RingHom.ker φ := by
  choose I hI using fun x : L.sub => mem_ideal ((shrink_le ..).mp h _ x.2)
  refine ⟨⨆ x, I x, fun φ => ?_⟩
  rw [iSup_le_iff,le_def,map_sub,spanMap_le]
  exact ⟨fun h x => (hI x φ).mp (h x.2),fun h x hx => (hI ⟨x,hx⟩ φ).mpr (h _)⟩

lemma le_ideal' {L M : Lat p n A} (h : Commens L M) :
    ∃ I : Ideal A, ∀ {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p] (φ : A →+* B),
      L.map φ ≤ M.map φ ↔ I ≤ RingHom.ker φ := by
  obtain ⟨_,h⟩ := h
  exact le_ideal h.1

lemma field_mem {M : Lat p n A} {v : Vec p n A} {d : ℕ} (hv : scale d v ∈ M.sub)
    (h : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      mapVec φ v ∈ (M.map φ).sub) : v ∈ M.sub := by
  obtain ⟨I,hI⟩ := mem_ideal hv
  have t := (hI (RingHom.id _)).mpr (fun x hx =>
    Space.perfect_zero p x (fun _ _ _ _ φ => (hI φ).mp (h φ) hx))
  simpa [show mapVec (RingHom.id _) v = v by ext; simp] using t

lemma field_le {L M : Lat p n A} (h : Commens L M)
    (h' : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      L.map φ ≤ M.map φ) : L ≤ M := by
  obtain ⟨I,hI⟩ := le_ideal' h
  have t := (hI (RingHom.id _)).mpr (fun x hx =>
    Space.perfect_zero p x (fun _ _ _ _ φ => (hI φ).mp (h' φ) hx))
  simpa using t

lemma field_eq {L M : Lat p n A} (h : Commens L M)
    (h' : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      L.map φ = M.map φ) : L = M :=
  le_antisymm (field_le h (fun φ => (h' φ).le)) (field_le h.symm (fun φ => (h' φ).ge))

lemma commens_le_iff {L M : Lat p n A} (h : Commens L M) (φ : A →+* B)
    (hφ : Function.Injective φ) : L.map φ ≤ M.map φ ↔ L ≤ M := by
  obtain ⟨I,hI⟩ := le_ideal' h
  refine ⟨fun e => ?_,fun h => map_mono _ h⟩
  have t := (hI (RingHom.id _)).mpr (fun _ hx =>
    hφ (by rw [map_zero]; exact (hI φ).mp e hx))
  simpa using t

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
