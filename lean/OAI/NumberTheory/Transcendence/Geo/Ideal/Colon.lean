module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import Mathlib.RingTheory.Ideal.Colon

/-! # Ideal quotients -/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Colon with denominator an ideal. -/
def quotBy (I J : Ideal R) : Ideal R := I.colon J

variable {I J K : Ideal R}

lemma mem_quotBy {a : R} : a ∈ I.quotBy J ↔ ∀ b ∈ J, a * b ∈ I :=
  Submodule.mem_colon

lemma mem_quotBy_span_singleton {a b : R} :
    a ∈ I.quotBy (span {b}) ↔ a * b ∈ I :=
  mem_colon_span_singleton

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I :=
  ⟨fun h ↦ mul_le.mpr fun _ ha _ hb ↦ mem_quotBy.mp (h ha) _ hb,
   fun h _ ha ↦ mem_quotBy.mpr fun _ hb ↦ h (mul_mem_mul ha hb)⟩

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma le_quotBy : I ≤ I.quotBy J :=
  le_quotBy_iff.mpr mul_le_left

lemma quotBy_mono {I' J' : Ideal R} (h : I ≤ I') (h' : J' ≤ J) :
    I.quotBy J ≤ I'.quotBy J' :=
  le_quotBy_iff.mpr ((mul_mono le_rfl h').trans (quotBy_mul_le.trans h))

variable (I J K)

lemma map_quotBy_le (φ : R →+* S) :
    (I.quotBy J).map φ ≤ (I.map φ).quotBy (J.map φ) := by
  rw [le_quotBy_iff, ← Ideal.map_mul]
  exact map_mono quotBy_mul_le

lemma quotBy_top : I.quotBy ⊤ = I :=
  le_antisymm (by simpa using (quotBy_mul_le (I := I) (J := ⊤))) le_quotBy

lemma quotBy_sup : I.quotBy (J ⊔ K) = I.quotBy J ⊓ I.quotBy K :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, mul_sup, sup_le_iff,
    le_inf_iff, le_quotBy_iff, le_quotBy_iff]

lemma quotBy_mul : I.quotBy (J * K) = (I.quotBy K).quotBy J :=
  eq_of_forall_le_iff fun _ ↦ by rw [le_quotBy_iff, le_quotBy_iff, le_quotBy_iff, mul_assoc]

lemma bot_quotBy_span_eq_bot (x : R) :
    (⊥ : Ideal R).quotBy (span {x}) = ⊥ ↔ x ∈ R⁰ := by
  rw [← le_bot_iff, mem_nonZeroDivisors_iff_right]
  exact ⟨fun h _ e ↦ h (mem_quotBy_span_singleton.mpr e),
    fun h _ e ↦ h _ (mem_quotBy_span_singleton.mp e)⟩

lemma _root_.IsLocalization.map_quotBy (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    (I.quotBy J).map (algebraMap R A) =
      (I.map (algebraMap R A)).quotBy (J.map (algebraMap R A)) := by
  induction J, hJ using Submodule.fg_induction with
  | singleton x =>
    change (I.quotBy (span {x})).map _ = (I.map _).quotBy ((span {x}).map _)
    rw [Ideal.map_span, Set.image_singleton]
    apply (Function.LeftInverse.injective (IsLocalization.map_under M A))
    ext y
    rw [mem_under, mem_under, mem_quotBy_span_singleton, ← map_mul,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M,
      IsLocalization.algebraMap_mem_map_algebraMap_iff M]
    simp only [mem_quotBy_span_singleton, mul_assoc]
  | sup J₁ J₂ _ _ ih₁ ih₂ =>
    rw [Ideal.map_sup, quotBy_sup, quotBy_sup, IsLocalization.map_inf M, ih₁, ih₂]

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {x : X}

lemma Represents.quotBy {I J : IdealFamily X} {U : X.Opens} (hU : IsAffineOpen U)
    {A B : Ideal Γ(X, U)} (h : Represents I A) (h' : Represents J B) (hB : B.FG) :
    Represents (fun y ↦ (I y).quotBy (J y)) (A.quotBy B) := by
  intro y hy
  dsimp only
  rw [← h y hy, ← h' y hy]
  let := (X.germOs U y hy).toAlgebra
  have : IsLocalization (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl (X.Os y) :=
    hU.isLocalization_stalk ⟨y,hy⟩
  exact IsLocalization.map_quotBy (hU.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl _ A hB

lemma QCAt.quotBy {I J : IdealFamily X} (h : QCAt x I) (h' : FGAt x J) :
    QCAt x (fun y ↦ (I y).quotBy (J y)) := by
  obtain ⟨U,hx,A,hA⟩ := h
  obtain ⟨V,hv,hv',B,hB,hr⟩ := h'.exists_affine_nhds (U.isOpen.eventually_mem hx)
  exact ⟨V,hv,_,(hA.res (homOfLE (fun y ↦ hv' y))).quotBy V.2 hr hB⟩

lemma FGAt.quotBy {I J : IdealFamily X} [IsLocallyNoetherian X]
    (h : FGAt x I) (h' : FGAt x J) :
    FGAt x (fun y ↦ (I y).quotBy (J y)) :=
  (h.qcAt.quotBy h').fgAt

/-- Ideal quotient (in quasi-coherent ideals); agrees stalkwise when the denominator is FG. -/
def quotBy (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ K : {K // K * J ≤ I}, K.val

variable {I J K : X.IdealSheafData}

lemma stalk_quotBy_le (x : X) :
    (I.quotBy J).stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  rw [quotBy, stalk_iSup]
  exact iSup_le fun K ↦ Ideal.le_quotBy_iff.mpr
    (by rw [← stalk_mul]; exact stalk_mono K.property x)

lemma le_quotBy_iff_stalk :
    K ≤ I.quotBy J ↔ ∀ x, K.stalk x ≤ (I.stalk x).quotBy (J.stalk x) := by
  refine ⟨fun h x ↦ (stalk_mono h x).trans (stalk_quotBy_le x), fun h ↦ ?_⟩

  have : K * J ≤ I := by simpa only [le_iff_stalk, stalk_mul, ← Ideal.le_quotBy_iff] using h
  exact le_iSup (fun K : {K // K * J ≤ I} ↦ K.val) ⟨K,this⟩

lemma le_quotBy_iff : K ≤ I.quotBy J ↔ K * J ≤ I := by
  rw [le_quotBy_iff_stalk, le_iff_stalk]
  simp only [Ideal.le_quotBy_iff, stalk_mul]

lemma quotBy_mul_le : I.quotBy J * J ≤ I :=
  le_quotBy_iff.mp le_rfl

lemma stalk_quotBy (I : X.IdealSheafData) (h : J.FG) (x : X) :
    (I.quotBy J).stalk x = (I.stalk x).quotBy (J.stalk x) := by
  have hh y := (I.qcAt_stalk y).quotBy (h.fgAt y)
  have le : ofStalk _ hh ≤ I.quotBy J := by rw [le_quotBy_iff_stalk, stalk_ofStalk]; intro; rfl
  have := stalk_mono le x
  rw [stalk_ofStalk] at this
  exact le_antisymm (stalk_quotBy_le x) this

lemma ideal_quotBy (I : X.IdealSheafData) (h : J.FG) (U : X.affineOpens) :
    (I.quotBy J).ideal U = (I.ideal U).quotBy (J.ideal U) :=
  ideal_ext U.2 fun x hx ↦ by
    rw [map_germOs_ideal, stalk_quotBy _ h]
    exact ((I.represents_ideal U).quotBy U.2 (J.represents_ideal U) (h U) x hx).symm

lemma comap_quotBy_le {Y : Scheme.{u}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I.quotBy J).comap f ≤ (I.comap f).quotBy (J.comap f) := by
  rw [le_quotBy_iff, ← comap_mul]
  exact comap_mono f quotBy_mul_le

lemma IsCartier.bot_quotBy (h : I.IsCartier) : (⊥ : X.IdealSheafData).quotBy I = ⊥ :=
  ext_stalk fun x ↦ by
    obtain ⟨a,ha,e⟩ := h.exists_stalk x
    rw [stalk_quotBy _ h.fg, e, stalk_bot, Ideal.bot_quotBy_span_eq_bot]
    exact ha

lemma isCartier_of_bot_quotBy (hf : I.FG) (h : (⊥ : X.IdealSheafData).quotBy I = ⊥)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier where
  fg := hf
  exists_stalk x := by
    obtain ⟨a,e⟩ := he x
    refine ⟨a,?_,e⟩
    have := congrArg (stalk · x) h
    change stalk _ x = _ at this
    rwa [stalk_quotBy _ hf, stalk_bot, e, Ideal.bot_quotBy_span_eq_bot] at this

lemma isCartier_of_comap {Y : Scheme.{u}} (f : Y ⟶ X) (hd : f.ker = ⊥)
    (hc : (I.comap f).IsCartier) (hf : I.FG)
    (he : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine isCartier_of_bot_quotBy hf ?_ he
  have := comap_quotBy_le ⊥ I f
  rwa [comap_bot, hc.bot_quotBy, le_bot_iff, comap_eq_bot_iff, hd, le_bot_iff] at this

end AlgebraicGeometry.Scheme.IdealSheafData
