module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree
public import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal
public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate

/-!
# Admissible markings

Variant of the Drinfeld condition: the product of the sections' ideals
inside torsion vanishes, tested also on sublevels. This file treats the
geometric condition itself. Representability is treated later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace EC.Pt
open AlgebraicGeometry CategoryTheory Limits

variable {E : EC R}

lemma exists_eqIdeal (P Q : E.Pt) :
    ∃ I : Ideal R, ∀ {S : Type} [CommRing S] (f : R →+* S),
      I ≤ RingHom.ker f ↔ P.map f = Q.map f := by
  have : Plane.IsSeparated := ⟨inferInstance⟩
  obtain ⟨I,e,he⟩ := (IsClosedImmersion.Spec_iff
    (f := equalizer.ι P.val.hom Q.val.hom)).mp inferInstance
  change _ = e.hom ≫ Sp.map (Ideal.Quotient.mk I) at he
  refine ⟨I, fun {S} _ f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply Pt.ext
    apply Scheme.pt.ext
    change Sp.map f ≫ _ = Sp.map f ≫ _
    have hh := equalizer.condition P.val.hom Q.val.hom
    rw [he, Category.assoc, Category.assoc, cancel_epi] at hh
    rw [← Ideal.Quotient.lift_comp_mk I f (fun _ ha => h ha), Sp.map_comp,
      Category.assoc, Category.assoc, hh]
  · have hh : Sp.map f ≫ P.val.hom = Sp.map f ≫ Q.val.hom :=
      congrArg (·.val.hom) h
    obtain ⟨g,hg⟩ := Sp.ptEquiv.symm.surjective
      (⟨equalizer.lift _ hh ≫ e.hom⟩ : (Sp (R ⧸ I)).pt S)
    have hf : g.comp (Ideal.Quotient.mk I) = f := by
      apply Sp.ptEquiv.symm.injective
      apply Scheme.pt.ext
      replace hg := congrArg Scheme.pt.hom hg
      change Sp.map (g.comp _) = Sp.map f
      change Sp.map g = _ ≫ _ at hg
      rw [Sp.map_comp,hg,Category.assoc,← he,equalizer.lift_ι]
    rw [← hf]
    intro a ha
    simp [RingHom.mem_ker,(Ideal.Quotient.eq_zero_iff_mem.mpr ha)]

/-- Ideal of coincidence of two points. -/
def eqIdeal (P Q : E.Pt) : Ideal R :=
  (exists_eqIdeal P Q).choose

lemma eqIdeal_le_ker (P Q : E.Pt) (f : R →+* S) :
    P.eqIdeal Q ≤ RingHom.ker f ↔ P.map f = Q.map f :=
  (exists_eqIdeal P Q).choose_spec f

lemma eqIdeal_le (P Q : E.Pt) (I : Ideal R) :
    P.eqIdeal Q ≤ I ↔ P.map (Ideal.Quotient.mk I) = Q.map (Ideal.Quotient.mk I) := by
  rw [← eqIdeal_le_ker, Ideal.mk_ker]

lemma eqIdeal_eq_bot (P Q : E.Pt) : P.eqIdeal Q = ⊥ ↔ P = Q := by
  have h : RingHom.ker (RingHom.id R) = ⊥ := rfl
  simpa [map_id,h] using eqIdeal_le_ker P Q (RingHom.id R)

lemma eqIdeal_map (P Q : E.Pt) (f : R →+* S) :
    (P.map f).eqIdeal (Q.map f) = (P.eqIdeal Q).map f := by
  refine eq_of_forall_ge_iff fun I => ?_
  rw [eqIdeal_le, map_map, map_map, Ideal.map_le_iff_le_comap]
  refine (eqIdeal_le_ker P Q ((Ideal.Quotient.mk I).comp f)).symm.trans ?_
  change _ ≤ Ideal.comap f (RingHom.ker (Ideal.Quotient.mk I)) ↔ _
  rw [Ideal.mk_ker]

lemma eqIdeal_iso (P Q : E.Pt) {F : EC R} (e : E.Iso F) :
    (e.pt P).eqIdeal (e.pt Q) = P.eqIdeal Q := by
  refine eq_of_forall_ge_iff fun I => ?_
  rw [eqIdeal_le, eqIdeal_le, Iso.map_pt, Iso.map_pt]
  exact (e.map _).pt.injective.eq_iff

end EC.Pt



namespace LLC.Mark

open scoped Matrix

variable {n m : ℕ} [NeZero n]

def coverIdeal (α : Mark n R) (P : α.E.Pt) : Ideal R :=
  ∏ v : Vec n, P.eqIdeal (α.mark v)

lemma coverIdeal_map (α : Mark n R) (P) (f : R →+* S) :
    (α.map f).coverIdeal (P.map f) = (α.coverIdeal P).map f := by
  unfold coverIdeal
  change _ = Ideal.mapHom f _
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => EC.Pt.eqIdeal_map ..

lemma coverIdeal_iso {α β : Mark n R} (e : α.Iso β) (P) :
    β.coverIdeal (e.iso.pt P) = α.coverIdeal P := by
  simp_rw [coverIdeal, ← e.pt_mark, EC.Pt.eqIdeal_iso]

lemma coverIdeal_change (α : Mark n R) (g) (P) :
    (α.change g).coverIdeal P = α.coverIdeal P := by
  let σ : Equiv.Perm (Vec n) :=
    ⟨fun v => g.val *ᵥ v, fun v => g⁻¹.val *ᵥ v, by intro; simp, by intro; simp⟩
  exact Equiv.prod_comp σ (fun v => EC.Pt.eqIdeal P (α.mark v))


def CoversNow (α : Mark n R) : Prop :=
  ∀ (P : α.E.Pt), n • P = 0 → α.coverIdeal P = ⊥

/-- Product of section ideals in n-torsion vanishes, functorially. -/
def Covers (α : Mark n R) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] (f : R →+* S), (α.map f).CoversNow

namespace Covers

variable {α β : Mark n R}

lemma now (h : α.Covers) : α.CoversNow := α.map_id ▸ h (RingHom.id R)

lemma map (h : α.Covers) (f : R →+* S) : (α.map f).Covers :=
  @fun _ _ g => α.map_map f g ▸ h (g.comp f)

lemma iso (h : α.Covers) (e : α.Iso β) : β.Covers := by
  intro S _ f P hP
  obtain ⟨Q,rfl⟩ := (e.map f).iso.pt.surjective P
  rw [coverIdeal_iso]
  rw [← map_nsmul, map_eq_zero_iff _ (e.map f).iso.pt.injective] at hP
  exact h f Q hP

lemma change (h : α.Covers) (g) : (α.change g).Covers := by
  intro S _ f
  rw [map_change]
  intro P hP
  rw [coverIdeal_change]
  exact h f P hP

lemma onto {K : Type} [Field K] {α : Mark n K} (h : α.Covers) : α.Onto := by
  intro P hP
  obtain ⟨v,_,hv⟩ := Finset.prod_eq_zero_iff.mp (h.now P hP)
  exact ⟨v, ((P.eqIdeal_eq_bot _).mp hv).symm⟩

end Covers


/-- Drinfeld-type admissibility: product condition including at every sublevel. -/
def Admissible (α : Mark n R) : Prop :=
  ∀ ⦃m : ℕ⦄ [NeZero m] (d : m ∣ n), (α.restrict d).Covers

namespace Admissible

variable {α β : Mark n R}

lemma covers (h : α.Admissible) : α.Covers := α.restrict_refl ▸ h (dvd_refl _)

lemma restrict [NeZero m] (h : α.Admissible) (d : m ∣ n) : (α.restrict d).Admissible :=
  @fun _ _ e => by rw [restrict_restrict]; exact h _

omit [NeZero n] in
lemma map (h : α.Admissible) (f : R →+* S) : (α.map f).Admissible :=
  @fun _ _ d => (h d).map f

omit [NeZero n] in
lemma iso (h : α.Admissible) (e : α.Iso β) : β.Admissible :=
  @fun _ _ d => (h d).iso (e.restrict d)

omit [NeZero n] in
lemma change (h : α.Admissible) (g) : (α.change g).Admissible :=
  @fun _ _ d => by rw [restrict_change]; exact (h d).change _

lemma onto {K : Type} [Field K] {α : Mark n K} (h : α.Admissible) : α.Onto :=
  h.covers.onto

end Admissible

end LLC.Mark

/-! ### Unit-level torsion -/

namespace EC.Pt

open AlgebraicGeometry CategoryTheory Limits

private lemma clopen_range {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
    [IsClosedImmersion j] (x : X.pt R) :
    ∃ s : R, ∀ {S : Type} [CommRing S] (f : R →+* S),
      x.map f ∈ Set.range j.pt ↔ IsUnit (f s) := by
  have hj : IsClopen (Set.range j) :=
    ⟨j.isClosedEmbedding.isClosed_range,j.isOpenEmbedding.isOpen_range⟩
  obtain ⟨s,_,hs⟩ := PrimeSpectrum.isClopen_iff.mp (hj.preimage x.hom.continuous)
  refine ⟨s, fun {S} _ f => ?_⟩
  have hr (p : Sp S) : (x.map f).hom p ∈ Set.range j ↔ f s ∉ p.asIdeal :=
    Set.ext_iff.mp hs (Sp.map f p)
  constructor
  · rintro ⟨y,hy⟩
    by_contra hu
    obtain ⟨I,hI,hmem⟩ := exists_max_ideal_of_mem_nonunits hu
    have := hr ⟨I,inferInstance⟩
    rw [← hy] at this
    exact this.mp ⟨_,rfl⟩ hmem
  · intro hu
    have h : Set.range (x.map f).hom ⊆ Set.range j := by
      rintro _ ⟨p,rfl⟩
      exact (hr p).mpr fun hm => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm hu)
    exact ⟨⟨IsOpenImmersion.lift _ _ h⟩,Scheme.pt.ext (IsOpenImmersion.lift_fac ..)⟩

private lemma unram_open {X Y : Scheme.{0}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] [IsSeparated f]
    (x y : X.pt R) (h : f.pt x = f.pt y) :
    ∃ s : R, ∀ {S : Type} [CommRing S] (i : R →+* S),
      x.map i = y.map i ↔ IsUnit (i s) := by
  have pb := IsPullback.of_hasPullback f f
  obtain ⟨s,hs⟩ := clopen_range (pullback.diagonal f) (pb.ptLift x y h)
  refine ⟨s, fun i => ?_⟩
  rw [← hs]
  constructor
  · intro he
    refine ⟨x.map i, pb.pt_ext ?_ ?_⟩ <;> simp [← Scheme.pt.pt_comp, he]
  · rintro ⟨w,e⟩
    have hx := congrArg (pullback.fst f f).pt e
    have hy := congrArg (pullback.snd f f).pt e
    simp [← Scheme.pt.pt_comp] at hx hy
    exact hx.symm.trans hy

lemma eq_of_nsmul_open {E : EC R} (P Q : E.Pt) {n : ℕ}
    (hu : IsUnit (n:R)) (h₁ : n • P = n • Q) :
    ∃ s : R, ∀ {S : Type} [CommRing S] (f : R →+* S),
      P.map f = Q.map f ↔ IsUnit (f s) := by
  have := Hom.etale_natCast (E := E) n hu
  obtain ⟨s,hs⟩ := unram_open (n : E.End).mor.hom
    (E.lift (RingHom.id R) P) (E.lift (RingHom.id R) Q)
    (by
      erw [← Hom.lift_act, ← Hom.lift_act, Hom.natCast_act, Hom.natCast_act]
      exact congrArg _ h₁)
  refine ⟨s, fun f => ?_⟩
  erw [← hs,map_lift,map_lift,(E.lift_injective _).eq_iff]
  rfl

lemma eq_of_nsmul_local {E : EC R} (P Q : E.Pt) {n : ℕ}
    (f : R →+* S) [IsLocalHom f]
    (hu : IsUnit (n:R)) (h₁ : n • P = n • Q) (h₂ : P.map f = Q.map f) :
    P = Q := by
  obtain ⟨s,hs⟩ := eq_of_nsmul_open P Q hu h₁
  have : IsUnit s := (isUnit_map_iff f s).mp ((hs f).mp h₂)
  simpa [map_id] using (hs (RingHom.id R)).mpr this

lemma isAff_of_field {E : EC R} {P : E.Pt}
    (h : ∀ {K : Type} [Field K] (f : R →+* K), P.map f ≠ 0) :
    P.IsAff := by
  intro x _
  have hh := isAff_iff.mpr (h ((Sp R).ptRes x).toRingHom)
  replace hh := PSpace.inChart_iff.mp hh.chart
  rw [val_map, ← P.val.pt_hom, Sp.pt_toRingHom, Scheme.pt.support_pt, Scheme.pt.support_ptRes] at hh
  exact hh

lemma isAff_of_ac {E : EC R} {P : E.Pt}
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (f : R →+* K), P.map f ≠ 0) :
    P.IsAff := by
  apply isAff_of_field
  intro K _ f hf
  let i := algebraMap K (AlgebraicClosure K)
  apply h (i.comp f)
  rw [← map_map,hf,map_zero]
  rfl

end EC.Pt


namespace LLC

/-- EC facts needed in the geometric argument. -/
class ModelProof.Torsion : Prop where
  degree {R : Type} [CommRing R] (E : EC R) (n : ℕ) :
    (n : E.End).HasDegree (n^2)
  ac {K : Type} [Field K] [IsAlgClosed K] (E : EC K) (n : ℕ) (h : IsUnit (n:K)) :
    Nonempty (Vec n ≃+ E.torsion n)

namespace Mark

variable {n : ℕ}

def markLin (α : Mark n R) : Vec n →ₗ[ZMod n] α.E.torsion n :=
  (α.mark.codRestrict _ α.killed).toZModLinearMap n

lemma markLin_val (α : Mark n R) (v) : (α.markLin v).val = α.mark v := rfl

lemma markLin_surj (α : Mark n R) :
    Function.Surjective α.markLin ↔ α.Onto :=
  ⟨fun h P hP => let ⟨v,hv⟩ := h ⟨P,hP⟩; ⟨v,congrArg Subtype.val hv⟩,
    fun h P => let ⟨v,hv⟩ := h P.val P.prop; ⟨v,Subtype.ext hv⟩⟩

lemma markLin_inj (α : Mark n R) :
    Function.Injective α.markLin ↔ Function.Injective α.mark :=
  (Subtype.val_injective.of_comp_iff α.markLin).symm

open ModelProof
variable [Torsion] {K : Type} [Field K]

lemma exists_full_tf [IsAlgClosed K] (hu : IsUnit (n:K)) (E : EC K) :
    ∃ α : Mark n K, α.E = E ∧ α.Full := by
  obtain ⟨e⟩ := Torsion.ac E n hu
  refine ⟨⟨E, (E.torsion n).subtype.comp e⟩, rfl, (full_field _).mpr ?_⟩
  exact Subtype.val_injective.comp e.injective

variable [NeZero n]

lemma full_iff_onto_tf [IsAlgClosed K] (hu : IsUnit (n:K)) (α : Mark n K) :
    α.Full ↔ α.Onto := by
  obtain ⟨e⟩ := Torsion.ac α.E n hu
  rw [full_field, ← markLin_inj, ← markLin_surj]
  exact Finite.injective_iff_surjective_of_equiv e.toEquiv

lemma Full.onto_field_tf {α : Mark n K} (h : α.Full) (hu : IsUnit (n:K)) : α.Onto := by
  let i := algebraMap K (AlgebraicClosure K)
  apply Onto.of_map i i.injective
  exact (full_iff_onto_tf (by simpa using hu.map i) _).mp (h.map i)

variable {α : Mark n R}

lemma Covers.full (h : α.Covers) (hu : IsUnit (n:R)) : α.Full := by
  intro v hv
  apply EC.Pt.isAff_of_ac
  intro K _ _ f
  exact ((full_iff_onto_tf (by simpa using hu.map f) _).mpr (h.map f).onto v hv).ne_zero

lemma Admissible.full (h : α.Admissible) (hu : IsUnit (n:R)) : α.Full :=
  h.covers.full hu

lemma Full.onto_local_tf [IsLocalRing R] (h : α.Full) (hu : IsUnit (n:R)) : α.Onto := by
  intro P hP
  let f := IsLocalRing.residue R
  obtain ⟨v,hv⟩ := (h.map f).onto_field_tf (by simpa using hu.map f) (P.map f)
    (by rw [← EC.Pt.map_nsmul, hP, EC.Pt.map_zero])
  exact ⟨v,EC.Pt.eq_of_nsmul_local _ _ f hu ((α.killed v).trans hP.symm) hv⟩

lemma Full.coversNow_local [IsLocalRing R] (h : α.Full) (hu : IsUnit (n:R)) : α.CoversNow := by
  intro P hP
  obtain ⟨v,rfl⟩ := h.onto_local_tf hu P hP
  exact Finset.prod_eq_zero (Finset.mem_univ v) ((EC.Pt.eqIdeal_eq_bot _ _).mpr rfl)

lemma Full.coversNow (h : α.Full) (hu : IsUnit (n:R)) : α.CoversNow := by
  intro P hP
  suffices hl : ∀ {S : Type} [CommRing S] [IsLocalRing S] (f : R →+* S),
      (α.coverIdeal P).map f = ⊥ by
    apply Ideal.eq_of_localization_maximal
    intro p hp
    rw [hl,Ideal.map_bot]
  intro S _ _ f
  rw [← coverIdeal_map]
  exact (h.map f).coversNow_local (by simpa using hu.map f) _
    (by rw [← EC.Pt.map_nsmul, hP, EC.Pt.map_zero])

lemma Full.covers (h : α.Full) (hu : IsUnit (n:R)) : α.Covers := by
  intro S _ f
  exact (h.map f).coversNow (by simpa using hu.map f)

lemma Full.admissible (h : α.Full) (hu : IsUnit (n:R)) : α.Admissible := by
  intro m _ d
  exact (h.restrict d).covers (isUnit_of_dvd_unit (Nat.cast_dvd_cast d) hu)

end Mark
end LLC

/-! ## A coordinate by translation

With an auxiliary point C (whose 2 and n multiples are suitably affine),
x(P+C)−x(C) gives one coordinate z on n-torsion that separates
functorially. -/

namespace LLC.Shift

variable {n : ℕ} {E : EC R} {C P Q : E.Pt}

/-- Translated x-coordinate, normalized at the identity. -/
def z (C P : E.Pt) : R :=
  (P+C).x - C.x

@[simp] lemma z_zero (C : E.Pt) : z C 0 = 0 := by simp [z]

/-- Disjointness hypothesis on the auxiliary point C. -/
def Good (n : ℕ) (C : E.Pt) : Prop :=
  (n • (C+C)).IsAff

lemma Good.map (h : Good n C) (f : R →+* S) : Good n (C.map f) := by
  unfold Good at *
  simpa using h.map f

namespace Good

variable (h : Good n C)
include h

lemma sum_aff (hP : n • P = 0) (hQ : n • Q = 0) :
    ((P+C)+(Q+C)).IsAff := by
  have he : n • ((P+C)+(Q+C)) = n • (C+C) := by simp [smul_add,hP,hQ]
  apply EC.Pt.isAff_of_field
  intro K _ f hz
  have hf : ((n • (C+C)).map f).IsAff := EC.Pt.IsAff.map h f
  apply hf.ne_zero
  rw [← he, EC.Pt.map_nsmul, hz, smul_zero]

lemma add_aff (hP : n • P = 0) : (P+C).IsAff := by
  apply EC.Pt.isAff_of_field
  intro K _ f hz
  apply ((h.sum_aff hP hP).map f).ne_zero
  rw [EC.Pt.map_add, hz, add_zero]

lemma aff : C.IsAff := by simpa using h.add_aff (smul_zero n)

lemma map_z (hP : n • P = 0) (f : R →+* S) :
    f (z C P) = z (C.map f) (P.map f) := by
  rw [z,z,map_sub,← EC.Pt.map_add,(h.add_aff hP).x_map,h.aff.x_map]

omit h in
private lemma aff_ext (hp : P.IsAff) (hq : Q.IsAff) (hs : (P+Q).IsAff)
    (hx : P.x = Q.x) : P = Q := by
  have hu : IsUnit (P.y - (-Q).y) := by
    by_contra hn
    obtain ⟨I,hI,hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    let f := Ideal.Quotient.mk I
    let := Ideal.Quotient.field I
    have hz : f _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub,sub_eq_zero] at hz
    apply (hs.map f).ne_zero
    rw [EC.Pt.map_add, add_eq_zero_iff_eq_neg, ← EC.Pt.map_neg]
    exact (hp.map f).ext (hq.neg.map f)
      (by rw [hp.x_map,hq.neg.x_map,hq.x_neg,hx])
      (by rw [hp.y_map,hq.neg.y_map,hz])
  apply hp.ext hq hx
  apply sub_eq_zero.mp
  apply hu.mul_right_eq_zero.mp
  rw [hq.y_neg]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
  have ep := hp.equation
  rw [hx] at ep
  linear_combination ep - hq.equation

lemma ext (hP : n • P = 0) (hQ : n • Q = 0) (hz : z C P = z C Q) : P = Q :=
  add_right_cancel (aff_ext (h.add_aff hP) (h.add_aff hQ) (h.sum_aff hP hQ)
    (sub_left_inj.mp hz))

lemma eqIdeal (hP : n • P = 0) (hQ : n • Q = 0) :
    P.eqIdeal Q = Ideal.span {z C P - z C Q} := by
  refine eq_of_forall_ge_iff fun I => ?_
  rw [EC.Pt.eqIdeal_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub,h.map_z hP,h.map_z hQ,sub_eq_zero]
  exact ⟨fun e => congrArg _ e, (h.map _).ext
    (by rw [← EC.Pt.map_nsmul,hP,EC.Pt.map_zero])
    (by rw [← EC.Pt.map_nsmul,hQ,EC.Pt.map_zero])⟩

lemma eqIdeal_zero (hP : n • P = 0) : P.eqIdeal 0 = Ideal.span {z C P} := by
  rw [h.eqIdeal hP (smul_zero n), z_zero, sub_zero]

lemma z_dvd (hP : n • P = 0) (a : ℤ) : z C P ∣ z C (a • P) := by
  rw [← Ideal.span_singleton_le_span_singleton, ← h.eqIdeal_zero hP,
    ← h.eqIdeal_zero (by rw [smul_comm, hP, smul_zero])]
  rw [EC.Pt.eqIdeal_le]
  have he := (EC.Pt.eqIdeal_le P 0 _).mp le_rfl
  rw [EC.Pt.map_zsmul,he,EC.Pt.map_zero,smul_zero]

end Good

variable [NeZero n] {α : Mark n R} {C : α.E.Pt}

lemma prod_zero (h : Good n C) (ha : α.Covers) (P) (hP : n • P = 0) :
    ∏ v : Vec n, (z C P - z C (α.mark v)) = 0 := by
  rw [← Ideal.mem_bot, ← ha.now P hP]
  exact Ideal.prod_mem_prod (fun v _ => by rw [h.eqIdeal hP (α.killed v)]; exact Ideal.mem_span_singleton_self _)


end LLC.Shift
end OAI.NumberTheory.Transcendence.Modularity
