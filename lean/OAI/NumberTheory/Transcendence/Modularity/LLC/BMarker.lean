module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BJetDvr
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CLinksComp
public import OAI.NumberTheory.Transcendence.Modularity.EC.LiftTheory
public import OAI.NumberTheory.Transcendence.Modularity.EC.KernelTheory

import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Localization.Cardinality
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Modularity.Base
import OAI.NumberTheory.Transcendence.Modularity.EC.MapFiber


noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local IsLocalRing

variable {q : Nat.Primes}

section
open Cardinal

private lemma small_dvr {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] (r : R →+* k) (hr : Function.Surjective r) (hs : #k ≤ 𝔠) :
    #R ≤ 𝔠 := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have e := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht
  choose s h using hr
  have (x : R) : t ∣ x - s (r x) :=
    Ideal.mem_span_singleton.mp (e ▸ le_maximalIdeal (RingHom.ker_ne_top r)
      (RingHom.mem_ker.mpr (by rw [map_sub, h, sub_self])))
  choose f hf using this
  have fac (n : ℕ) (x y : R) (h : ∀ i, r (f^[i] x) = r (f^[i] y)) :
      x - y ∈ maximalIdeal R ^ n := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      have : x - y = t * (f x - f y) := by
        rw [mul_sub, ← hf, ← hf, show r x = r y from h 0]
        simp
      rw [pow_succ', this]
      exact Ideal.mul_mem_mul (by rw [e]; exact Ideal.mem_span_singleton_self _)
        (ih _ _ (fun i => h (i+1)))
  have hi : Function.Injective (fun x : R => fun i => r (f^[i] x)) := by
    intro x y hxy
    rw [← sub_eq_zero, ← Ideal.mem_bot,
      ← (maximalIdeal R).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top']
    exact Ideal.mem_iInf.mpr fun n => fac n x y (congrFun hxy)
  apply (mk_le_of_injective hi).trans
  rw [mk_arrow, mk_nat, lift_id, lift_id]
  exact (power_le_power_right hs).trans continuum_power_aleph0.le

private lemma into_complex (K : Type) [Field K] [CharZero K] (h : #K ≤ 𝔠) :
    Nonempty (K →+* ℂ) := by
  suffices Nonempty (K →ₐ[ℚ] ℂ) from this.map fun f => f.toRingHom
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  apply Fields.algHom_trdeg
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0
      (aleph0_lt_continuum.trans_eq mk_complex.symm), mk_complex]
  exact (mk_subtype_le _).trans h

private lemma small_kBar (q : Nat.Primes) : #(kBar q) ≤ 𝔠 :=
  calc
    _ ≤ #(OBar q) := mk_le_of_surjective residue_surjective
    _ ≤ #(Qpbar q) := mk_subtype_le _
    _ ≤ #ℂ := mk_le_of_injective (ιp q).injective
    _ = _ := mk_complex

end

variable {R k : Type} [CommRing R] [IsDomain R] [Field k]

private lemma horizontal {A : Type} [CommRing A] [Algebra R A] [Module.Flat R A]
    (r : R →+* k) (x : A →+* k) (hx : x.comp (algebraMap R A) = r) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (i : R →+* K) (y : A →+* K),
      Function.Injective i ∧ y.comp (algebraMap R A) = i ∧
      ∀ s : A →+* R, i.comp s = y → r.comp s = x := by
  have := RingHom.ker_isPrime x
  obtain ⟨P,hP,_,hl⟩ := Ideal.exists_ideal_le_liesOver_of_le (RingHom.ker x)
    (show ⊥ ≤ Ideal.under R (RingHom.ker x) from bot_le)
  let K := AlgebraicClosure P.ResidueField
  let y := (algebraMap P.ResidueField K).comp (algebraMap A P.ResidueField)
  have hy : RingHom.ker y = P := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, ← RingHom.mem_ker,
      Ideal.ker_algebraMap_residueField]
  refine ⟨K,_,inferInstance,_,y,?_,rfl,fun s hs => RingHom.ext fun a => ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot]
    change (RingHom.ker y).under R = ⊥
    rw [hy]
    exact hl.over.symm
  · rw [← hx, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker]
    apply hP
    rw [← hy,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact RingHom.congr_fun hs _

private lemma kernel_horizontal {E F : EC R} (f : E.Hom F)
    [IsFinite f.mor.hom] [Flat f.mor.hom]
    (r : R →+* k) (P : (E.map r).Pt) (hP : (f.map r).pt P = 0) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (i : R →+* K) (Q : (E.map i).Pt),
      Function.Injective i ∧ (f.map i).pt Q = 0 ∧
      ∀ Z : E.Pt, f.pt Z = 0 → Z.map i = Q → Z.map r = P := by
  have hp : f.act r P = (0 : F.Pt).map r := by rwa [← f.pt_map, EC.Pt.map_zero]
  obtain ⟨K,_,_,i,y,hi,hy,h⟩ := horizontal r _ (f.fiberEval_comp _ _ _ hp)
  obtain ⟨Q,hQ,rfl⟩ := f.fiberEval_surj _ i y hy
  refine ⟨K,_,‹_›,i,Q,hi,by rw [f.pt_map,hQ, EC.Pt.map_zero],?_⟩
  intro Z hZ e
  let d := RingHom.id R
  let Z' : (E.map d).Pt := Z
  have hz : f.act d Z' = (0 : F.Pt).map d := by
    change f.act (RingHom.id R) Z' = (0 : F.Pt).map (RingHom.id R)
    rw [f.act_id, EC.Pt.map_zero]
    exact hZ
  specialize h (f.fiberEval 0 d Z' hz)
  rw [f.fiberEval_map 0 d Z' hz i, f.fiberEval_map 0 d Z' hz r] at h
  erw [f.fiberEval_eq_iff, f.fiberEval_eq_iff] at h
  exact EC.Pt.ext (h ⟨rfl, congrArg EC.Pt.val e⟩).2

variable {m n : Lvl} {g : GLAd} [EC.KernelTheory]

open scoped Matrix

public lemma ColLink.links [CharZero R] {α : Mark n R} {β : Mark m R}
    {hg : Scaled m n g} {f : α.E.Hom β.E} (H : ColLink α β hg f)
    (hd : f.HasDegree hg.degree) {x} (hx : Models x α)
    (r : R →+* k) :
    Links (α.map r) (β.map r) hg (f.map r) := by
  refine ⟨BasicLinks.of_marking (H.map r) (fun P hP => ?_), hd.map r⟩
  have := hd.finite hg.degree_ne
  have := hd.flat hg.degree_ne
  obtain ⟨K,_,_,i,Q,hi,hQ,h⟩ := kernel_horizontal f r P hP
  have : CharZero K := ⟨fun a b e => Nat.cast_injective (hi (by simpa using e))⟩
  have hf : f.map i ≠ 0 := (hd.map i).ne_zero hg.degree_ne
  have hK : Finite (f.map i).pt.ker := EC.Hom.finite_ker hf
  have J := @basicLinks_of_card K _ m n g (α.map i) (β.map i) (f.map i) hg _
    (hx.map i).full_rat (H.map i) (Nat.le_of_dvd hg.degree_pos
      (((EC.KernelTheory.law K).card_dvd _).trans (hd.map i).degree.dvd)) hK
  obtain ⟨v,hv⟩ := (J.ker Q).mp hQ
  exact ⟨v, h (α.col (hg.ker *ᵥ v)) (H.ker v) hv⟩

section
variable [IsAlgClosed k]

variable {α : Mark n k} {β β' : Mark m k} {hg : Scaled m n g}
    {φ : α.E.Hom β.E}

public lemma Links.factor_mark (H : Links α β hg φ) {ψ} (J : Links α β' hg ψ) :
    ∃ i : β.Iso β', i.iso.hom.comp φ = ψ :=
  H.marking.factor_iso J.marking
    ((EC.KernelTheory.law k).iso_of_kernel _ _ H.ne_zero
      (H.degree.trans J.degree.symm) (H.kerPt_eq.symm.trans J.kerPt_eq))

public lemma Links.unique_mark (H : Links α β hg φ) {ψ} (J : Links α β hg ψ)
    {y} (hy : Models y β) : φ = ψ :=
  let ⟨i,hi⟩ := H.factor_mark J
  hy.unique_factor H.marking J.marking ⟨i.iso,hi⟩

end

section

variable [EC.LiftTheory] [Moves] [IsDiscreteValuationRing R] [CharZero R]

open Cardinal

public lemma Models.integral_links {x : (X n).pt R} {α} (hx : Models x α)
    (hg : Scaled m n g) {β} (hy : Models ((move hg.dom).pt x) β)
    (r : R →+* kBar q) (hr : Function.Surjective r) :
    ∃ f, ColLink α β hg f ∧ Links (α.map r) (β.map r) hg (f.map r) := by
  obtain ⟨j⟩ := into_complex (FractionRing R)
    ((mk_fractionRing R).le.trans (small_dvr r hr (small_kBar q)))
  let i := algebraMap R (FractionRing R)
  obtain ⟨φ,H⟩ := ((hx.map i).move_iff j hg (hy.map i)).mp (Scheme.pt.pt_map ..)
  obtain ⟨f,rfl⟩ := EC.LiftTheory.extend_dvr α.E β.E φ
  have h : ColLink α β hg f := ColLink.of_map i (IsFractionRing.injective ..) H.marking
  have hd : f.HasDegree hg.degree := by
    rw [← H.degree, EC.Hom.degree_map]
    exact f.hasDegree_degree
  exact ⟨f,h,h.links hd hx r⟩

end

namespace JetDvr

section
omit [EC.KernelTheory]

variable {x : (X n).pt (kBar q)} {α : Mark n (kBar q)}

private lemma ne (w : whole q n) : (q.val : (whole q n).Os w) ≠ 0 := by
  let f := Fiber.snd (X n) (UR q)
  let y := f w
  let P := y.asIdeal
  have : P.IsPrime := (show PrimeSpectrum (UR q) from y).isPrime
  let := ((Sp (UR q)).ptOs y).toRingHom.toAlgebra
  have : IsLocalization P.primeCompl ((Sp (UR q)).Os y) := Sp.isLocalization_ptOs y
  have : CharZero ((Sp (UR q)).Os y) :=
    charZero_of_injective_algebraMap (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  rw [← map_natCast (f.mapOs w), map_ne_zero_iff _ (f.faithfullyFlat_mapOs w).injective]
  exact Nat.cast_ne_zero.mpr q.prop.ne_zero

private abbrev center (x : (X n).pt (kBar q)) :=
  Fiber.point x (algebraMap (UR q) (kBar q))

private lemma surj (x : (X n).pt (kBar q)) :
    Function.Surjective ((center x).evalOs' _ (wholePt_eq x).symm) := by
  have h := congrArg (fun p => ((Fiber.snd _ _).pt p).toRingHom)
    ((center x).ptOs_map_evalOs' _ (wholePt_eq x).symm)
  rw [Scheme.pt.pt_map, Sp.toRingHom_map, Fiber.snd_point, Sp.toRingHom_pt] at h
  intro a
  obtain ⟨b,rfl⟩ := surjective_UR_kBar q a
  exact ⟨_, RingHom.congr_fun h b⟩

private def ofWhole (T : Slice (center x)) : Slice x where
  ring := T.ring
  pt := (Fiber.fst _ _).pt T.pt
  red := T.red
  onto := T.onto
  spec := by rw [← Scheme.pt.pt_map, T.spec, Fiber.fst_point]

public lemma slice (hx : Models x α) : Nonempty (Slice x) :=
  have := hx.regular hx.safe
  (nonempty_slice (wholePt_eq x).symm (dim_wholePt _) (ne _) (surj x)).map ofWhole

open CategoryTheory Jt

public lemma test_jet (hx : Models x α) (u v : X n ⟶ X m) (s : ℕ)
    (he : u.pt x = v.pt x)
    (test : ∀ T : Slice x, u.pt (trunc T.pt s) = v.pt (trunc T.pt s)) :
    JetEq (Fiber.xmap (UR q) u) (Fiber.xmap (UR q) v) (wholePt x) s := by
  have := hx.regular hx.safe
  apply jetEq_of_slice (wholePt_eq x).symm (dim_wholePt _) (ne _) (surj x)
    (by rw [wholePt_xmap, he, wholePt_xmap])
  intro T
  apply Fiber.pt_ext
  · rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, Fiber.xmap, Fiber.xmap,
      Fiber.map_fst, Fiber.map_fst, Scheme.pt.pt_comp, Scheme.pt.pt_comp, pt_trunc]
    exact test (ofWhole T)
  · rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, Fiber.xmap, Fiber.xmap,
      Fiber.map_snd,Fiber.map_snd]

namespace Slice

variable (T : Slice x)

public lemma good (hm : Safe q m) : m.Good T.ring := by
  apply hm.good
  rw [← isUnit_map_iff T.red,map_natCast, CharP.cast_eq_zero]
  simp

public lemma mark (hx : Models x α) : ∃ β, Models T.pt β :=
  Models.exists_of_interior (T.good hx.safe)
    (by rw [← Scheme.pt.support_map T.pt T.red, T.spec]; exact hx.interior)

end Slice
end
end JetDvr

variable [Moves] [EC.LiftTheory]

public lemma Models.spec_links (hg : Scaled m n g)
    {x : (X n).pt (kBar q)} {α β} (hx : Models x α) (hy : Models ((move hg.dom).pt x) β) :
    ∃ φ, Links α β hg φ := by
  obtain ⟨T⟩ := JetDvr.slice hx
  obtain ⟨A,hA⟩ := T.mark hx
  obtain ⟨B,hB⟩ := hA.exists_move hg.dom (T.good hy.safe)
  obtain ⟨φ,_,H⟩ := hA.integral_links hg hB T.red T.onto
  have ha := hA.map T.red
  have hb := hB.map T.red
  rw [T.spec] at ha
  rw [← Scheme.pt.pt_map, T.spec] at hb
  exact ⟨_, H.iso (ha.toIso hx) (hb.toIso hy)⟩

/-- Also for transitions of degree divisible by q. -/
public lemma Models.move_spec {hg : Scaled m n g}
    {x : (X n).pt (kBar q)} {y : (X m).pt (kBar q)} {α β}
    (hx : Models x α) (hy : Models y β) {φ} (H : Links α β hg φ) :
    (move hg.dom).pt x = y := by
  obtain ⟨β',hz⟩ := hx.exists_move hg.dom hy.good
  obtain ⟨ψ,J⟩ := hx.spec_links hg hz
  obtain ⟨e,_⟩ := J.factor_mark H
  exact (hz.iso e).unique hy

namespace StrataSpec

public theorem MarkerLaw.assemblyStep : MarkerLaw where
  links_special := Models.spec_links
  move_of_links_special := fun _ hx hy => hx.move_spec hy
  links_unique_special := fun _ _ hy _ _ H J => H.unique_mark J hy

end StrataSpec

end OAI.NumberTheory.Transcendence.Modularity.LLC
