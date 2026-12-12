module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Isogeny
public import OAI.NumberTheory.Transcendence.Modularity.EC.DegreeComp
import OAI.NumberTheory.Transcendence.Modularity.EC.Short
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

/-!
# Degree of multiplication

For the universal smooth Weierstrass cubic, `[n]` is finite étale on inverting
`n` so has degree determined by the complex uniformization. Specializing, this
implies over any field that `[n]` is nonzero (`n ≠ 0`): in the case when the
characteristic divides `n`, consider also `[n+1]`. Hence `[n]` on the
universal family is everywhere finite flat.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC.Hom

variable {R S : Type} [CommRing R] [CommRing S] {k : Type} [Field k]

section Ker

variable {E F : EC k} {f : E.Hom F}

lemma ne_zero_of_tangent (ht : f.tangent ≠ 0) : f ≠ 0 := by
  rintro rfl; exact ht tangent_zero

lemma ne_zero_of_etale (f : E.Hom F) [Etale f.mor.hom] : f ≠ 0 :=
  ne_zero_of_tangent ((etale_iff f).mp inferInstance).ne_zero

variable [IsAlgClosed k]

private noncomputable def kerEquiv (f : E.Hom F) :
    {x // f.mor.pt x = (F.points (RingHom.id _)).symm 0} ≃ f.pt.ker :=
  Equiv.subtypeEquiv (E.points _) fun x =>
    (F.points _).eq_symm_apply.trans
      (by rw [← act_points]; rfl)


lemma finite_ker (hf : f ≠ 0) : Finite f.pt.ker := by
  have := (over_field hf).1
  have := f.mor.finite_pointsFiber ((F.points (RingHom.id _)).symm 0)
  exact Finite.of_equiv _ (kerEquiv f)

lemma degree_eq_card_ker (f : E.Hom F) [Etale f.mor.hom] :
    f.degree = Nat.card f.pt.ker := by
  have hf := ne_zero_of_etale f
  obtain ⟨_,_⟩ := over_field hf
  rw [← Nat.card_congr (kerEquiv f),
      ← f.mor.finrank_eq_card_pointsFiber _ (fun x _ => f.mor.hom.etaleAt _)]
  exact (f.hasDegree_degree.finrank (degree_ne hf) _).symm

end Ker

open scoped UpperHalfPlane

private lemma short (τ : ℍ) (n : ℕ) (hn : n ≠ 0) :
    (n : (Short τ).End).degree = n^2 := by
  have : NeZero n := ⟨hn⟩
  have := etale_natCast (E := Short τ) n (isUnit_iff_ne_zero.mpr (NeZero.ne _))
  rw [degree_eq_card_ker]
  let g := shortLevel τ n
  let f := (n : (Short τ).End)
  have hg (x) : f.pt (g x) = 0 := by
    rw [natCast_pt, ← _root_.map_nsmul, show n • x = 0 by ext; simp, _root_.map_zero]
  let G (x) : f.pt.ker := ⟨g x,hg x⟩
  have bij : Function.Bijective G := by
    refine ⟨fun _ _ h => shortLevel_injective τ n (congrArg Subtype.val h), ?_⟩
    rintro ⟨P,h⟩
    change (n : (Short τ).End).pt P = 0 at h

    rw [natCast_pt] at h
    obtain ⟨x,hx⟩ := shortLevel_surj τ n P h
    exact ⟨x,Subtype.ext hx⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card]
  simp [ZMod.card]

private lemma specializes {E : EC R} {n d : ℕ} (h : (n : E.End).HasDegree d)
    (F : EC S) (i : R →+* S) (he : E.map i = F) : (n : F.End).HasDegree d := by
  simpa only [mapTo_natCast] using h.mapTo i he he

private lemma via_short {E : EC R} [IsDomain R] (n : ℕ) (hn : n ≠ 0)
    (hh : ∀ {k : Type} [Field k] (i : R →+* k), (n : (E.map i).End) ≠ 0)
    (sp : ∃ i : R →+* ℂ, E.map i = Short UpperHalfPlane.I) :
    (n : E.End).HasDegree (n^2) := by
  obtain ⟨_,_⟩ := finite_flat_all (f := (n : E.End)) (fun i => by rw [map_natCast]; exact hh i)
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  have h := hasDegree_of_finite_flat (f := (n : E.End))
  obtain ⟨i,hi⟩ := sp
  rw [← (specializes h _ i hi).degree, short _ _ hn] at h
  exact h

open Universal

private lemma field_unit (E : EC k) (n : ℕ) (hn : (n : k) ≠ 0) :
    (n : E.End).degree = n^2 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnA : (n : A) ≠ 0 := fun e => hn (by
    rw [← _root_.map_natCast (specialize E),e,_root_.map_zero])
  let B := Localization.Away (n : A)
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hnA)
  have hnB : IsUnit (n : B) := by
    rw [← _root_.map_natCast (algebraMap A B)]
    exact IsLocalization.Away.algebraMap_isUnit _
  let G := family.map (algebraMap A B)
  have sp {k : Type} [Field k] (F : EC k) (hne : (n : k) ≠ 0) :
      ∃ i : B →+* k, G.map i = F := by
    refine ⟨IsLocalization.Away.lift (n : A) (g := specialize F)
      (by rw [_root_.map_natCast]; exact hne.isUnit), ?_⟩
    rw [EC.map_map]
    convert map_specialize F using 2
    exact RingHom.ext (by intro x; rw [RingHom.comp_apply,IsLocalization.Away.lift_eq])
  obtain ⟨i,hi⟩ := sp E hn
  refine (specializes (via_short n hn0 ?_ (sp _ (Nat.cast_ne_zero.mpr hn0))) _ i hi).degree
  intro k _ j
  apply ne_zero_of_tangent
  rw [tangent_natCast, ← _root_.map_natCast j]
  exact (hnB.map j).ne_zero

private lemma field_ne (E : EC k) (n : ℕ) (hn : n ≠ 0) :
    (n : E.End) ≠ 0 := by
  intro h
  have hc := congrArg tangent h
  rw [tangent_natCast, tangent_zero] at hc
  have e := field_unit E (n+1) (by simp [hc])
  rw [Nat.cast_add, Nat.cast_one, h, zero_add, degree_one] at e
  nlinarith [Nat.pos_of_ne_zero hn]

theorem natCast_hasDegree (E : EC R) (n : ℕ) : (n : E.End).HasDegree (n^2) := by
  obtain rfl|hn := eq_or_ne n 0
  · simpa using (zero_hasDegree (E := E) (F := E))
  exact specializes (via_short n hn (fun _ => field_ne _ n hn)
    ⟨_,map_specialize _⟩) E _ (map_specialize E)

@[simp] lemma degree_natCast [Nontrivial R] (E : EC R) (n : ℕ) :
    (n : E.End).degree = n^2 :=
  (natCast_hasDegree E n).degree

variable {E F G : EC R} {f : E.Hom F} {d : ℕ}

lemma HasDegree.neg (h : f.HasDegree d) : (-f).HasDegree d := by
  simpa [neg_comp,one_comp] using F.negIso.hasDegree.comp h

theorem intCast_hasDegree (E : EC R) (n : ℤ) :
    (n : E.End).HasDegree (n.natAbs ^ 2) := by
  cases n with
  | ofNat n => simpa using natCast_hasDegree E n
  | negSucc n => simpa using (natCast_hasDegree E (n+1)).neg

@[simp] lemma degree_intCast [Nontrivial R] (E : EC R) (n : ℤ) :
    (n : E.End).degree = n.natAbs ^ 2 :=
  (intCast_hasDegree E n).degree

@[simp] lemma degree_ofNat [Nontrivial R] (E : EC R) (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : E.End).degree = n ^ 2 :=
  degree_natCast E n

instance [Nontrivial R] : CharZero E.End :=
  ⟨fun m n h => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).mp
    ((degree_natCast E m).symm.trans ((congrArg degree h).trans (degree_natCast E n)))⟩

lemma HasDegree.nsmul (h : f.HasDegree d) (n : ℕ) :
    (n • f).HasDegree (n^2 * d) := by
  simpa using (natCast_hasDegree _ n).comp h

lemma HasDegree.zsmul (h : f.HasDegree d) (n : ℤ) :
    (n • f).HasDegree (n.natAbs^2 * d) := by
  simpa using (intCast_hasDegree _ n).comp h

section Local

variable [IsLocalRing R]

@[simp] lemma degree_neg (f : E.Hom F) : (-f).degree = f.degree :=
  f.hasDegree_degree.neg.degree

@[simp] lemma degree_nsmul (n : ℕ) (f : E.Hom F) :
    (n • f).degree = n^2 * f.degree :=
  (f.hasDegree_degree.nsmul n).degree

@[simp] lemma degree_zsmul (n : ℤ) (f : E.Hom F) :
    (n • f).degree = n.natAbs^2 * f.degree :=
  (f.hasDegree_degree.zsmul n).degree

lemma degree_comp (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).degree = g.degree * f.degree :=
  (g.hasDegree_degree.comp f.hasDegree_degree).degree

lemma degree_mul (f g : E.End) :
    (f * g).degree = f.degree * g.degree :=
  degree_comp ..

lemma degree_pow (f : E.End) (n : ℕ) :
    (f ^ n).degree = f.degree ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,degree_mul,ih]

lemma comp_eq_zero (g : F.Hom G) (f : E.Hom F) :
    g.comp f = 0 ↔ g = 0 ∨ f = 0 := by
  rw [← degree_eq_zero,degree_comp,mul_eq_zero,degree_eq_zero,degree_eq_zero]

lemma comp_injective_right (hf : f ≠ 0) :
    Function.Injective (f.comp (E := G)) := by
  intro g h e
  apply sub_eq_zero.mp
  exact ((comp_eq_zero f (g - h)).mp (by rw [comp_sub,e,sub_self])).resolve_left hf


lemma comp_injective_left (hf : f ≠ 0) :
    Function.Injective (fun g : F.Hom G => g.comp f) := by
  intro g h e
  change g.comp f = h.comp f at e
  apply sub_eq_zero.mp
  exact ((comp_eq_zero (g - h) f).mp (by rw [sub_comp,e,sub_self])).resolve_right hf

instance : IsDomain E.End :=
  have : NoZeroDivisors E.End := ⟨fun {_ _} => (comp_eq_zero _ _).mp⟩
  NoZeroDivisors.to_isDomain _

instance : IsAddTorsionFree (E.Hom F) :=
  ⟨fun {n} hn _ _ h => comp_injective_right (f := (n : F.End)) (Nat.cast_ne_zero.mpr hn)
    (by simpa only [natCast_comp] using h)⟩

end Local

end OAI.NumberTheory.Transcendence.Modularity.EC.Hom

namespace OAI.NumberTheory.Transcendence.Modularity.EC

lemma nsmul_surjective {k : Type} [Field k] [IsAlgClosed k] (E : EC k)
    {n : ℕ} (hn : n ≠ 0) : Function.Surjective (n • · : E.Pt → E.Pt) := by
  intro P
  obtain ⟨Q,h⟩ := Hom.pt_surjective (f := (n : E.End)) (Nat.cast_ne_zero.mpr hn) P
  exact ⟨Q,(Hom.natCast_pt ..).symm.trans h⟩

end OAI.NumberTheory.Transcendence.Modularity.EC
