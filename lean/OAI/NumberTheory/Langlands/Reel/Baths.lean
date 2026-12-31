module

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import OAI.NumberTheory.Langlands.Reel.Negatives
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.Linear
import OAI.NumberTheory.Langlands.Newton
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Developing characteristic polynomials

The agreement and bounds at a displacement transfer through a common
hub as long as the characteristic coefficients belong to its number
field and the local model has integral entries.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands Extensions
open _root_.Polynomial

section

private def poly {R : Type} [CommRing R] (s : Multiset R) : R[X] :=
  (s.map (X - C ·)).prod

variable {R : Type} [CommRing R]


private lemma cons (x : R) (s : Multiset R) :
    poly (x ::ₘ s) = poly s * X - poly s * C x := by rw [← mul_sub,mul_comm (poly s)]; simp [poly]

private lemma map_poly {S : Type} [CommRing S] (f : R →+* S) (s : Multiset R) :
    (poly s).map f = poly (s.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp [poly]
  | cons x s ih => simp [cons,ih]

private lemma integral (s : Multiset R) (b : R) (hb : IsIntegral ℤ b)
    (h : ∀ x ∈ s, IsIntegral ℤ (b*x)) (i : ℕ) :
    IsIntegral ℤ (b^s.card * (poly s).coeff i) := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    cases i <;> simp [poly,coeff_one,isIntegral_zero,isIntegral_one]
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    rw [cons, coeff_sub, coeff_mul_C, mul_sub,Multiset.card_cons,pow_succ']
    apply IsIntegral.sub
    · cases i with
      | zero => simp [isIntegral_zero]
      | succ i =>
        rw [coeff_mul_X,mul_assoc]
        exact hb.mul (ih h.2 i)
    · convert (ih h.2 i).mul h.1 using 1
      ring

private lemma size (θ : ℝ) (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = Real.exp θ) (i : ℕ) :
    ‖(poly s).coeff i‖ ≤ 2^s.card * Real.exp ((s.card-i : ℝ)*θ) := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    cases i
    · simp [poly]
    · simp [poly,coeff_one,(Real.exp_pos _).le]

  | cons x s ih =>
    simp only [Multiset.mem_cons,forall_eq_or_imp] at h
    rw [cons, coeff_sub, coeff_mul_C,Multiset.card_cons,pow_succ',mul_assoc,two_mul]
    push_cast
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · cases i with
      | zero => simp only [coeff_mul_X_zero,norm_zero]; positivity
      | succ i =>
        rw [coeff_mul_X]
        push_cast
        apply (ih h.2 i).trans
        exact le_of_eq (by ring_nf)
    · rw [norm_mul,h.1]
      refine (mul_le_mul_of_nonneg_right (ih h.2 _) (by positivity)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact le_of_eq (by ring_nf)

end

variable {n ℓ : ℕ} [Fact ℓ.Prime]

section

open IsAlgClosed Cardinal


-- As in mathlib IsAlgClosed.Classification, retaining the base field.
private lemma extend_emb (ι : QpBar ℓ ≃+* ℂ)
    {E : Type} [Field E] [NumberField E] (i : E →+* QpBar ℓ) (σ : E →+* ℂ) :
    ∃ τ : QpBar ℓ ≃+* ℂ, ∀ x, τ (i x) = σ x := by
  let := i.toAlgebra
  let := σ.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E (QpBar ℓ)
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis E ℂ
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have b : ℵ₀ < #ℂ := aleph0_lt_mk_iff.mpr inferInstance
  have c : #(QpBar ℓ) = #ℂ := Cardinal.eq.mpr ⟨ι.toEquiv⟩
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    rw [← Cardinal.eq,
      ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0 (c ▸ b),
      ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 b,c]
  have := isAlgClosure_of_transcendence_basis _ hs
  have := isAlgClosure_of_transcendence_basis _ ht
  let p := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv E e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ p.toRingEquiv,fun x => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap _ _ p.toRingEquiv (algebraMap E _ x)).trans
    (congrArg (algebraMap _ ℂ) (p.commutes x))

end


private lemma matrix_poly (A : Matrix (Fin n) (Fin n) ℂ) (s : Multiset ℂ)
    (h : ∀ m, s.powerSum m = (A ^ m).trace) :
    A.charpoly = poly s := by
  have e : s = A.charpoly.roots := by
    apply Multiset.eq_of_all_powerSum_eq
    intro m
    rw [h, Matrix.trace_eq_sum_roots_charpoly, ← Matrix.charpoly_toLin', Matrix.toLin'_pow,
      LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _), Matrix.charpoly_toLin']
    rfl
  rw [e]
  exact (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic

variable {ι : QpBar ℓ ≃+* ℂ} {D : Hub}

/-- Embeddings of a hub. -/
structure Port (D : Hub) (ι : QpBar ℓ ≃+* ℂ) where
  loc : D.K →+* QpBar ℓ
  isometry : Isometry loc
  arch x : ι (loc (D.ι x)) = D.σ x
  res : D.ℓ.val = ℓ

namespace Port
variable (j : Port D ι)

def num : D.E →+* QpBar ℓ := j.loc.comp D.ι

def int : integers D.K →+* QpBar ℓ :=
  j.loc.comp (integers D.K).toSubring.subtype

lemma int_injective : Function.Injective j.int :=
  j.loc.injective.comp Subtype.val_injective

lemma bridge (a : integers D.K) (h : j.int a ∈ Set.range j.num) :
    a ∈ Set.range D.loc := by
  obtain ⟨x,e⟩ := h
  have e' := j.loc.injective e
  exact ⟨⟨x, (D.mem_R x).mpr (by rw [e']; exact a.property)⟩,Subtype.ext e'⟩

end Port


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {S : OpenSubgroup (AbsGal ℚ)} {P : Param (galMask K S)}
    {X : FRep (QpBar ℓ) S} {R : Reel K} {τ : R.Tint D n}
    {x : galMask K S} {E : IntermediateField ℚ (QpBar ℓ)}
    {b d k : ℕ} {t : ℝ} {p : Nat.Primes}

private lemma arch_poly (r : R.Reads S) (neg : R.Negative P τ.T)
    (g : Agrees ι τ.w X P E b p t x) :
    (X.charpoly (galMask.gal K S x)).map ι.toRingHom =
      (τ.rep t (R.base.proj x)).charpoly := by
  rw [X.charpoly_eq]
  change (poly _).map _ = _
  rw [map_poly,RingEquiv.toRingHom_eq_coe]
  change poly ((X.roots _).map ι) = _
  rw [g.roots]
  have a : τ.Arch := neg.2 _ rfl
  have pow (m : ℕ) : (τ.T (R.base.proj x))^m = τ.T (R.base.proj (x^m : galMask K S)) := by
    induction m with
    | zero => simp [a.T_one]
    | succ m ih =>
      rw [pow_succ',pow_succ',ih,← a.T_mul ((r.paint x).mpr x.property),← map_mul]
      rfl
  refine (matrix_poly _ _ (fun m => ?_)).symm
  rw [Multiset.powerSum_map_mul, P.powerSum_roots, Tint.rep,
    smul_pow,Matrix.trace_smul,pow,neg.1]
  simp


theorem match_of_agrees (j : Port D ι) (hE : (E : Set _) ⊆ Set.range j.num)
    (r : R.Reads S) (neg : R.Negative P τ.T)
    (m : Matrix (Fin n) (Fin n) (integers D.K))
    (localPoly : m.charpoly.map j.int = X.charpoly (galMask.gal K S x))
    (word : τ.V k ((R.F k).proj (GalCompact.gal K x)) = m.map (Word.mk k))
    (dim : X.dim = n) (cost : b*n ≤ d)
    (g : Agrees ι τ.w X P E b p t x) :
    τ.Match d p t k ((R.q k).proj x) := by
  let s := X.roots (galMask.gal K S x)
  have n' : s.card = n := (X.card_roots _).trans dim
  obtain ⟨L,e⟩ : ∃ L, map D.loc L = m.charpoly := by
    rw [← mem_lifts,lifts_iff_coeff_lifts]
    intro i
    apply j.bridge
    rw [← coeff_map,localPoly]
    exact hE (g.coeff i)
  have lift i : j.num (L.coeff i) = (poly s).coeff i := by
    rw [X.charpoly_eq] at localPoly
    change j.int (D.loc (L.coeff i)) = _
    rw [← coeff_map,e,← coeff_map,localPoly];rfl
  refine ⟨L,?_,?_,fun i => ?_,fun σ i => ?_⟩
  · rw [Hub.red, ← map_map,e,label_proj,GalCompact.artin_apply,word,Matrix.charpoly_map]
  · rw [tr_proj,← arch_poly r neg g,X.charpoly_eq]
    ext i
    rw [coeff_map,coeff_map]
    exact (j.arch _).symm.trans (congrArg ι (lift i))

  · apply (isIntegral_algHom_iff j.num.toIntAlgHom j.num.injective).mp
    change IsIntegral ℤ (j.num _)
    rw [map_mul, map_pow,map_natCast,lift,
      show d=d-b*n+b*s.card from by rw [n',Nat.sub_add_cancel cost],pow_add,mul_assoc,pow_mul]
    exact ((isIntegral_natCast _).pow _).mul
      (integral _ _ ((isIntegral_natCast _).pow _) (fun _ ha => g.integral ha) _)
  · obtain ⟨σ',e'⟩ := extend_emb ι j.num σ
    have sz := size (τ.w*t/2) (s.map σ'.toRingHom) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
      exact g.pure hx σ') i
    rw [← map_poly,coeff_map, Multiset.card_map,n'] at sz
    rw [← e',lift]
    exact sz

end OAI.NumberTheory.Langlands.Reel
