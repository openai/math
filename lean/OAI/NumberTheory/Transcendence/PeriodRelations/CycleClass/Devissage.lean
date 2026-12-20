module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Resolution

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC

/-!
# Dévissage

Generation of G₀ by the structure sheaves of reduced irreducible closed subschemes, including
the codimension-filtered version we need (leading term given by cycle multiplicities).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Function Filter TopologicalSpace

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {X Y : Scheme.{0}}
section

variable {M N P : SheafM X}

/-- Support of a sheaf. -/
@[expose] public def supp (M : SheafM X) : Set X := {x | Nontrivial (M x)}

public lemma supp_closed (hm : M.FP) : IsClosed (supp M) :=
  isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx =>
    ((hm.ft x).eventually_subsingleton (not_nontrivial_iff_subsingleton.mp hx)).mono
      fun _ hy => not_nontrivial_iff_subsingleton.mpr hy

@[expose] public def len (M : SheafM X) (x : X) : ℕ∞ :=
  Module.length (X.𝒪 x) (M x)

namespace GenericLength

open IsLocalRing

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing S] [IsNoetherianRing S]

lemma finite_length (D : Type) [AddCommGroup D] [Module S D] [Module.Finite S D]
    (h : maximalIdeal S ∈ (Module.annihilator S D).minimalPrimes) :
    Module.length S D ≠ ⊤ := by
  have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ h
  let := Module.quotientAnnihilator (R := S) (M := D)
  have : IsScalarTower S (S ⧸ Module.annihilator S D) D :=
    .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (S ⧸ Module.annihilator S D) D :=
    Module.Finite.of_restrictScalars_finite S _ _
  rw [Module.length_eq_of_surjective
    (R := S ⧸ Module.annihilator S D) Ideal.Quotient.mk_surjective,
    Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨by infer_instance, by infer_instance⟩

lemma finite_length_loc {D E : Type}
    [AddCommGroup D] [Module S D] [Module R D] [IsScalarTower R S D]
    [Module.Finite S D] [Nontrivial D]
    [AddCommGroup E] [Module R E] [Module.Finite R E]
    (p : PrimeSpectrum R) [IsLocalization.AtPrime S p.asIdeal]
    (v : E →ₗ[R] D) [IsLocalizedModule p.asIdeal.primeCompl v]
    (h : ∀ q ∈ Module.support R E, q ≤ p → p ≤ q) :
    Module.length S D ≠ ⊤ := by
  refine finite_length D ⟨⟨inferInstance, le_maximalIdeal ?_⟩, ?_⟩
  · rw [Ne, Module.annihilator_eq_top_iff]
    exact not_subsingleton D
  rintro Q ⟨hQ,hq⟩ hle
  let q : PrimeSpectrum R := ⟨Q.under R, inferInstance⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S]
  refine Ideal.map_le_iff_le_comap.mpr (h q ?_ ?_)
  · apply Module.mem_support_iff_of_finite.mpr
    intro a ha
    change algebraMap R S a ∈ Q
    apply hq
    rw [← Ideal.mem_comap, Module.comap_annihilator]
    apply Module.mem_annihilator.mpr
    intro y
    obtain ⟨⟨x,b⟩,hx⟩ := IsLocalizedModule.surj p.asIdeal.primeCompl v y
    apply (IsLocalization.map_units S b).smul_left_cancel.mp
    rw [smul_zero, IsScalarTower.algebraMap_smul, smul_comm]
    change (b : R) • y = v x at hx
    rw [hx, ← map_smul, Module.mem_annihilator.mp ha, map_zero]
  · show Q.under R ≤ p.asIdeal
    rw [← IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal]
    exact Ideal.comap_mono hle

end

end GenericLength

public lemma len_generic [IsLocallyNoetherian X] (hm : M.FP) {x : X}
    (hx : Maximal (· ∈ supp M) x) : len M x ≠ ⊤ := by
  obtain ⟨U,aff,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let w := aff.affineData
  let z : U := ⟨x,hxU⟩
  let := M.germModule U
  let := (X.𝒪.germ U z ⟨z.property⟩).toAlgebra
  have := (ModSh.secModels_iff_loc w).mp (hm.qc.secModels aff)
  have := w.loc z
  have := hm.qc.ft_iff.mp hm.ft _ aff
  have := (hm.ft z).finite
  have : Nontrivial (M z) := hx.1
  have : IsScalarTower (X.𝒪.Sec U) (X.𝒪 z) (M z) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : IsNoetherianRing (X.𝒪 z) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk z))
  have : IsLocalRing (X.𝒪 z) := inferInstanceAs (IsLocalRing (X.presheaf.stalk z))
  change len M z ≠ ⊤
  refine GenericLength.finite_length_loc (S := X.𝒪 z) (w.toSpec z) (M.germLinear U z) ?_
  intro q
  obtain ⟨y,rfl⟩ := w.toSpec.surjective q
  have e (a b : U) : w.toSpec a ≤ w.toSpec b ↔ (b : X) ≤ a := by
    rw [PrimeSpectrum.le_iff_specializes, Scheme.le_iff_specializes,
      w.toSpec.isInducing.specializes_iff,
      Topology.IsInducing.subtypeVal.specializes_iff]
  rw [e,e]
  intro hy
  have := Module.mem_support_iff.mp hy
  apply hx.2
  exact (IsLocalizedModule.linearEquiv (w.toSpec y).asIdeal.primeCompl
    (LocalizedModule.mkLinearMap (w.toSpec y).asIdeal.primeCompl _) (M.germLinear U y)).injective.nontrivial

section Point

open Scheme.IdealSheafData
open IsLocalRing

public lemma point_support (x y : X) : y ∈ (pointIdeal x).support ↔ y ≤ x := by
  rw [support_pointIdeal, Scheme.le_iff_specializes]
  exact specializes_iff_mem_closure.symm

public lemma up {x y : X} (hle : y ≤ x) {p : X → Prop} (hp : ∀ᶠ z in nhds y, p z) : p x :=
  (hp.filter_mono (Scheme.le_iff_specializes.mp hle)).self_of_nhds

public lemma mem_point {x y : X} (hle : y ≤ x) {s : X.Raw} (hs : X.RegAt y s) :
    s y ∈ (pointIdeal x).stalk y ↔ ¬IsUnit (s x) := by
  constructor
  · intro h
    have hx := (pointIdeal x).mem_support_iff_stalk_le.mp ((point_support x x).mpr le_rfl)
    exact hx (up hle ((pointIdeal x).eventually_mem_stalk hs h))
  · intro h
    let f := X.fromSpecResidueField x
    have hr : Set.range f = {x} := Scheme.range_fromSpecResidueField x
    have hker : f.ker ≤ pointIdeal x :=
      le_support_iff_le_vanishingIdeal.mp
        (Closeds.closure_le.mpr (hr ▸ f.range_subset_ker_support))
    refine stalk_mono hker y ((f.mem_stalk_ker_iff hs).mpr (.of_forall fun z => ?_))
    have hz : ¬ IsUnit (s (f z)) := by
      rw [show f z = x from hr.subset ⟨z,rfl⟩]
      exact h
    change f.mapOs z (s (f z)) = 0
    by_contra hne
    apply hz
    rw [← isUnit_map_iff (f.mapOs z)]
    let e : (Spec (X.residueField x)).Os z ≃+* X.residueField x := by
      rw [show z = closedPoint (X.residueField x) from Subsingleton.elim ..]
      exact (stalkClosedPointIso (X.residueField x)).commRingCatIsoToRingEquiv
    exact (isUnit_map_iff e _).mp (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e e.injective).mpr hne))

public lemma point_self (x : X) :
    (pointIdeal x).stalk x = maximalIdeal (X.Os x) := by
  ext a
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  exact mem_point le_rfl hs

public lemma supp_closedMod (I : X.IdealSheafData) : supp (closedMod I) = I.support := by
  ext x
  change Nontrivial (X.Os x ⧸ I.stalk x) ↔ x ∈ I.support
  rw [I.mem_support_iff_stalk_ne_top, Ideal.Quotient.nontrivial_iff]

public lemma supp_point (x : X) :
    supp (closedMod (pointIdeal x)) = closure {x} := by
  rw [supp_closedMod, support_pointIdeal]
  rfl

public lemma len_point (x : X) : len (closedMod (pointIdeal x)) x = 1 := by
  change Module.length (X.Os x) (X.Os x ⧸ (pointIdeal x).stalk x) = 1
  rw [point_self]
  change Module.length (X.Os x) (ResidueField (X.Os x)) = 1
  rw [Module.length_eq_of_surjective (R := ResidueField (X.Os x)) (residue_surjective)]
  exact Module.length_eq_one ..

lemma mem_point_of_smul {x y : X} {m : M.Raw} (hm : M.RegAt y m)
    (hx : m x ≠ 0) {a : X.Os y} (ha : a • m y = 0) :
    a ∈ (pointIdeal x).stalk y := by
  by_cases h : (pointIdeal x).stalk y = ⊤
  · rw [h]; trivial
  have hy : y ≤ x := (point_support _ _).mp ((pointIdeal x).mem_support_iff_stalk_ne_top.mpr h)
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  have hv := (X.regAt_𝒪.mpr hs).smul hm
  have hc : s x • m x = 0 := up hy (hv.eventuallyEq (M.regAt_zero _) ha)
  exact (mem_point hy hs).mpr fun hu => hx (hu.smul_eq_zero.mp hc)

end Point

namespace SES

public lemma sub (I : M.Sub) : SES I.subtype I.mkQ :=
  ⟨I.subtype_injective, fun _ => LinearMap.exact_subtype_mkQ _, I.mkQ_surjective⟩

@[expose] public def toRange (f : M.Hom N) : M.Hom f.range.mod :=
  f.codRestrict _ fun _ x => ⟨x,rfl⟩

public lemma range (f : M.Hom N) : SES f.ker.subtype (toRange f) where
  inj := f.ker.subtype_injective
  exact x y := by
    rw [Subtype.ext_iff]
    exact (f x).exact_subtype_ker_map _
  surj x y := by
    obtain ⟨t,ht⟩ := y.2
    exact ⟨t,Subtype.ext ht⟩

variable {i : M.Hom N} {p : N.Hom P} (h : SES i p)
include h

public lemma fp [IsLocallyNoetherian X] (hn : N.FP) (hp : P.FP) : M.FP :=
  .of_injective i h.inj (.of_left_exact i p h.inj h.exact hn.qc hp.qc) hn

public lemma left : supp M ⊆ supp N := by
  intro x (_ : Nontrivial (M x))
  exact (h.inj x).nontrivial

public lemma right : supp P ⊆ supp N := by
  intro x (_ : Nontrivial (P x))
  exact (h.surj x).nontrivial

public lemma length (x : X) : len N x = len M x + len P x :=
  Module.length_eq_add_of_exact _ _ (h.inj x) (h.surj x) (h.exact x)

end SES

public lemma len_zero (x : X) : len M x = 0 ↔ x ∉ supp M :=
  Module.length_eq_zero_iff.trans not_nontrivial_iff_subsingleton.symm

public lemma len_coker_surj (f : M.Hom N) (x : X) (h : Surjective (f x)) :
    len f.range.quotient x = 0 := by
  refine Module.length_eq_zero_iff.mpr ⟨?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := f.range.mkQ_surjective x a
  obtain ⟨b,rfl⟩ := f.range.mkQ_surjective x b
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (f.range x)).mpr (h _)

lemma generated_ne (hg : M.Generated) (x : X) (hx : Nontrivial (M x)) :
    ∃ m, M.RegOn Set.univ m ∧ m x ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := exists_ne (0 : M x)
  have e : (⊤ : Submodule (X.𝒪 x) (M x)) ≤ ⊥ := by
    rw [← hg x trivial]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    exact h m hm
  exact hz (e (x := z) trivial)

variable [IsLocallyNoetherian X]

lemma cut_ex {L : X.Line} (hL : L.IsAmple)
    (hm : M.FP) {x : X} (hx : x ∈ supp M) :
    ∃ (R C : SheafM X) (i : R.Hom M) (p : M.Hom C)
      (q : R.Hom (closedMod (pointIdeal x))),
      SES i p ∧ C.FP ∧ Surjective (q x) := by
  obtain ⟨n,hg,ht⟩ := ((hL.eventually_generated hm.qc hm.ft).and
    hL.eventually_globallyGenerated).exists
  let D := (L ^ n)⁻¹
  rw [← inv_inv (L ^ n)] at hg ht
  obtain ⟨m,hreg,hx'⟩ := generated_ne hg x hx
  obtain ⟨t,hreg',htx⟩ := ht x
  let f : D.toMod.Hom M := ModSh.homOfLine m hreg
  let g' : D.toMod.Hom X.𝒪.self := ModSh.homOfLine t (fun y _ => by
    have ht1 := (hreg' y).smul_twist (M := X.𝒪.self) (X.𝒪.regAt_one y)
    change X.𝒪.self.TwRegAt D⁻¹ y (t * (1 : X.Raw)) at ht1
    rwa [mul_one] at ht1)
  let g := (idealSub (pointIdeal x)).mkQ.comp g'
  have le : f.ker ≤ g.ker := by
    intro y a ha
    have hz := mem_point_of_smul (M := M.twist D⁻¹) (hreg (by trivial)) hx' ha
    exact (Submodule.Quotient.mk_eq_zero ((pointIdeal x).stalk y)).mpr
      (Ideal.mul_mem_right (t y) ((pointIdeal x).stalk y) hz)
  refine ⟨_,_, f.ker.liftQ f le_rfl, f.range.mkQ, f.ker.liftQ g le,
    ?_, ModSh.FP.coker f D.vb.fp.qc hm, ?_⟩
  · refine ⟨?_, ?_, f.range.mkQ_surjective⟩
    · intro y
      rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨a,rfl⟩ := f.ker.mkQ_surjective y a
      exact (Submodule.Quotient.mk_eq_zero (f.ker y)).mpr
    · intro y z
      refine (Submodule.Quotient.mk_eq_zero (f.range y)).trans ⟨?_,?_⟩
      · rintro ⟨a,rfl⟩
        exact ⟨f.ker.mkQ y a,rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨a,rfl⟩ := f.ker.mkQ_surjective y a
        exact ⟨a,rfl⟩
  · have surj : Surjective (g' x) := by
      intro (z : X.Os x)
      refine ⟨(z * ((htx.unit⁻¹).val) : X.Os x), ?_⟩
      exact Units.inv_mul_cancel_right z htx.unit
    intro z
    obtain ⟨a,rfl⟩ := ((idealSub (pointIdeal x)).mkQ_surjective x).comp surj z
    exact ⟨f.ker.mkQ x a,rfl⟩

/-- An additive invariant of coherent sheaves (additive on sheaves supported in S)
which vanishes on structure sheaves of primes vanishes identically there. -/
lemma devissage {A : Type*} [AddCommGroup A] (S : Set X) {L : X.Line}
    (hL : L.IsAmple) (hd : ∀ x : X, Order.coheight x < ⊤)
    (f : ∀ M : SheafM X, M.FP → A)
    (add : ∀ {M N P : SheafM X} {i : M.Hom N} {p : N.Hom P},
      SES i p → supp N ⊆ S → ∀ hm hn hp, f N hn = f M hm + f P hp)
    (zero : ∀ {M : SheafM X}, (∀ x : X, Subsingleton (M x)) → ∀ hm, f M hm = 0)
    (prime : ∀ x : X, closure {x} ⊆ S → f _ (closedMod_fp (pointIdeal x)) = 0) :
    ∀ M : SheafM X, supp M ⊆ S → ∀ hm, f M hm = 0 := by
  have := hL.compactSpace
  have : IsNoetherian X := {}
  suffices ∀ Z : Closeds X, ↑Z ⊆ S →
      ∀ M : SheafM X, supp M ⊆ Z → ∀ hm, f M hm = 0 from
    fun M hM hm => this ⟨_, supp_closed hm⟩ hM _ (Set.Subset.refl _) _
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z outer =>
    intro hZ
    by_cases h0 : (↑Z : Set X).Nonempty
    swap
    · exact fun _ h => zero (fun x => not_nontrivial_iff_subsingleton.mp
        (fun hx => h0 ⟨x,h hx⟩))
    obtain ⟨x,hx,hmax⟩ := (wellFounded_lt.onFun (f := (Order.coheight : X → ℕ∞))).has_min Z h0
    have hcl : closure {x} ⊆ (↑Z : Set X) :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) Z.isClosed
    intro M
    induction M using (wellFounded_lt.onFun (f := fun M => len M x)).induction with
    | h M inner =>
      intro hM hm
      by_cases hxM : x ∈ supp M
      swap
      · let W : Closeds X := ⟨_,supp_closed hm⟩
        have hlt : W < Z := lt_of_le_not_ge hM (fun h => hxM (h hx))
        exact outer W hlt (hM.trans hZ) _ (Set.Subset.refl _) hm
      have hlen : len M x ≠ ⊤ :=
        len_generic hm ⟨hxM, fun y hy hxy => by
          by_contra h
          exact hmax y (hM hy)
            (Order.coheight_strictAnti (lt_of_le_not_ge hxy h) (hd _))⟩
      obtain ⟨R,C,i,p,q,e,hc,hq⟩ := cut_ex hL hm hxM
      have hr := e.fp hm hc
      have hz := closedMod_fp (pointIdeal x)
      have hZx := (supp_point x).subset.trans hcl
      have e1 := SES.range q
      have e2 := SES.sub q.range
      have hf := ModSh.FP.coker q hr.qc hz
      have hg := e2.fp hz hf
      have hk := e1.fp hr hg
      have h0' := len_coker_surj q x hq
      have him : len q.range.mod x = 1 := by
        simpa [len_point, h0'] using (e2.length x).symm
      have gap : len M x = 1 + (len q.ker.mod x + len C x) := by
        rw [e.length, e1.length, him, add_comm _ (1 : ℕ∞), add_assoc]
      have lt : len q.ker.mod x + len C x < len M x := by
        rw [gap] at hlen ⊢
        exact ENat.lt_add_left (ne_top_of_le_ne_top hlen le_add_self) zero_lt_one
      have lt' : len q.range.quotient x < len M x := h0'.trans_lt (bot_le.trans_lt lt)
      have hrg : f _ hg = 0 := by
        have s := add e2 (hZx.trans hZ) hg hz hf
        rwa [prime _ (hcl.trans hZ), inner _ lt' (e2.right.trans hZx) hf, add_zero, eq_comm] at s
      rw [add e (hM.trans hZ) hr hm hc,
        add e1 ((e.left.trans hM).trans hZ) hk hr hg, hrg,
        inner _ (le_self_add.trans_lt lt) ((e1.left.trans e.left).trans hM) hk,
        inner _ (le_add_self.trans_lt lt) (e.right.trans hM) hc, add_zero, add_zero]

end

namespace Lead

open SFT
open K0

variable {k : Type} [Field k] (S : SchFT k) (r : ℕ)

-- As Cycle.Chow's fundamental, here for modules.
open Classical in
def lead {M : SheafM S.X} (hm : M.FP) : S.Cycles r :=
  Cycles.ofFn (fun x =>
    if Order.coheight x = r ∧ Maximal (· ∈ supp M) x
    then (len M x).toNat
    else 0)
    (by intro x h; split at h; exact ‹_ ∧ _›.1; contradiction)
    ((finite_maximal_points ⟨_,supp_closed hm⟩).subset (by
      intro x h; rw [Function.mem_support] at h; split at h
      · exact ‹_ ∧ _›.2
      · contradiction))

lemma lead_closed (I : S.X.IdealSheafData) :
    lead S r (closedMod_fp I) = S.fundamental r I := by
  classical
  apply Cycles.ext
  intro x
  rw [fundamental_coeff]
  change (if Order.coheight x = r ∧ Maximal (· ∈ supp (closedMod I)) x
    then _ else _) = _
  rw [supp_closedMod]
  rfl

def deep : Set S.X := {x | r ≤ Order.coheight x}

variable {S r}
variable {M N P : SheafM S.X}

lemma coeff (h : supp M ⊆ deep S r) (hm : M.FP) {x : S.X} (hx : Order.coheight x = r) :
    (lead S r hm).coeff x = (len M x).toNat ∧ len M x ≠ ⊤ := by
  classical
  change (if Order.coheight x = r ∧ Maximal (· ∈ supp M) x then _ else _) = _ ∧ _
  have h' : S.CodimGE r ⟨_,supp_closed hm⟩ := fun _ h0 => h h0
  by_cases he : x ∈ supp M
  · rw [ite_eq_left ⟨hx,h'.maximal he hx⟩]
    exact ⟨rfl,len_generic hm (h'.maximal he hx)⟩
  · rw [ite_eq_right (fun a => he a.2.1), (len_zero x).mpr he]
    decide

lemma cext {c d : S.Cycles r}
    (h : ∀ x, Order.coheight x = r → c.coeff x = d.coeff x) : c = d := by
  apply Cycles.ext
  intro x
  by_cases hx : Order.coheight x = r
  · exact h x hx
  · exact (not_imp_comm.mp Cycles.codim hx).trans (not_imp_comm.mp Cycles.codim hx).symm

lemma lead_add {i : M.Hom N} {p : N.Hom P}
    (e : SES i p) (h : supp N ⊆ deep S r)
    (hm : M.FP) (hn : N.FP) (hp : P.FP) :
    lead S r hn = lead S r hm + lead S r hp := by
  apply cext
  intro x hx
  have cm := coeff (e.left.trans h) hm hx
  have cp := coeff (e.right.trans h) hp hx
  rw [Cycles.coeff_add, cm.1, cp.1, (coeff h hn hx).1,
    e.length, ENat.toNat_add cm.2 cp.2, Nat.cast_add]

lemma lead_zero (h : ∀ x, Subsingleton (M x)) (hm : M.FP) :
    lead S r hm = 0 := by
  apply cext
  intro x hx
  rw [Cycles.coeff_zero, (coeff (fun _ hz => (not_nontrivial _ hz).elim) hm hx).1,
    (len_zero _).mpr (not_nontrivial _)]
  rfl

open Classical in
lemma lead_point (x : S.X) (h : closure {x} ⊆ deep S r) :
    lead S r (closedMod_fp (pointIdeal x)) =
      if hx : Order.coheight x = r then Cycles.prime x hx else 0 := by
  apply cext
  intro y hy
  rw [(coeff ((supp_point _).subset.trans h) _ hy).1]
  by_cases he : y = x
  · subst y
    rw [len_point, dite_eq_left hy, Cycles.coeff_prime, ite_eq_left rfl]
    rfl
  · have hr : r ≤ Order.coheight x := h (subset_closure rfl)
    have hv : y ∉ supp (closedMod (pointIdeal x)) := by
      rw [supp_closedMod]
      intro hv
      have hle := (point_support _ _).mp hv
      have lt := lt_of_le_not_ge hle (fun h' => he
        (((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp hle)).eq))
      exact (hy.le.trans hr).not_gt (Order.coheight_strictAnti lt (S.π.coheight_lt_top _))
    rw [(len_zero _).mpr hv]
    split
    · rw [Cycles.coeff_prime, ite_eq_right he]
      rfl
    · rfl

variable [IsQuasiProjective S.π]

public lemma fundamental (I : S.X.IdealSheafData) (hI : S.CodimGE r I.support) :
    closed I - cycle S r (S.fundamental r I) ∈ filt S.X (r+1) := by
  classical
  rw [← lead_closed]
  let q := QuotientAddGroup.mk' (filt S.X (r+1))
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple S.π
  apply (QuotientAddGroup.eq_zero_iff _).mp
  refine devissage (deep S r) hL S.π.coheight_lt_top
    (fun _ hm => q (G0.resolve _ (G0.mk hm) - cycle S r (lead S r hm))) ?_ ?_ ?_
    _ ((supp_closedMod I).subset.trans (fun _ hx => hI _ hx)) _
  · intro M N P i p e h hm hn hp
    rw [G0.relation e hm hn hp, lead_add e h hm hn hp, map_add, map_add,
      add_sub_add_comm, map_add]
  · intro M h hm
    rw [show G0.mk hm = 0 from KGroup.mk_zero _ h, lead_zero h]
    simp
  · intro x h
    change q (prime x - _) = 0
    rw [lead_point _ h]
    split
    · rw [cycle_prime, sub_self, map_zero]
    · rename_i hx
      have hr : r ≤ Order.coheight x := h (subset_closure rfl)
      rw [map_zero, sub_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (prime_mem (by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (lt_of_le_of_ne hr (Ne.symm hx))))

public lemma filt_zero (h : KRegular S.X) : filt S.X 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple S.π
  let q := QuotientAddGroup.mk' (filt S.X 0)
  have e : q.comp (G0.resolve S.X) = 0 := by
    apply KGroup.hom_ext
    intro M hm
    refine devissage Set.univ hL S.π.coheight_lt_top
      (fun _ hm => q (G0.resolve _ (G0.mk hm))) ?_ ?_ ?_ _ (Set.subset_univ _) hm
    · intro M N P i p e _ hm hn hp
      rw [G0.relation e hm hn hp, map_add, map_add]
    · intro M h hm
      rw [show G0.mk hm = 0 from KGroup.mk_zero _ h, map_zero, map_zero]
    · intro y _
      exact (QuotientAddGroup.eq_zero_iff _).mpr (prime_mem (x := y) (by simp))
  rw [← h.resolve_forget x]
  exact (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun e _)

end Lead

public lemma point_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    (pointIdeal (f x)).comap f = pointIdeal x := by
  unfold pointIdeal
  rw [Scheme.IdealSheafData.comap_vanishingIdeal_of_open]
  congr 1
  apply SetLike.coe_injective
  change f ⁻¹' closure {f x} = closure {x}
  rw [f.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]

public lemma PrimeFieldLaw.pull_open
    {k : Type} [Field k] {S : SchFT k} (hs : PrimeFieldLaw S)
    [IsLocallyNoetherian Y] (hy : PrimeLaw Y) (f : S.X ⟶ Y) [IsOpenImmersion f] :
    Surjective (K0.pull f) := by
  rw [← AddMonoidHom.range_eq_top]
  apply top_unique
  rw [← hs.filt_zero]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,_,rfl⟩
  refine ⟨K0.prime (f x), ?_⟩
  rw [K0.prime, hy.pull_flat hs.regular f inferInstance, point_open]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
