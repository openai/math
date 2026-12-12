module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Coordinate
public import Mathlib.Data.Nat.Factorial.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous Frobenius

For each projective scheme X, fix a special endomorphism `syn X m`
for each m. For sufficiently large m it acts by p^(m!) power in any
given coordinates. These actions are eventually natural.

Proof: in chosen coordinates, existence follows because a finite
number of homogeneous equations can be taken over finite fields.
Then use existence in Segre coordinates to compare with any other
coordinates or maps to projective space.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.Deep.Weil

variable {S : Setting} {X Y : SchFT S.O} {ι κ : Type}

lemma eventual_dvd (n : ℕ) (hn : 0 < n) : ∀ᶠ m in atTop, n ∣ Nat.factorial m :=
  (eventually_ge_atTop n).mono fun _ => Nat.dvd_factorial hn

private lemma eventual_elem (x : S.k) :
    ∀ᶠ m in atTop, iterateFrobenius S.k S.p (Nat.factorial m) x = x := by
  let L := IntermediateField.adjoin (ZMod S.p) ({x} : Set S.k)
  have : FiniteDimensional (ZMod S.p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : Finite L := Module.finite_of_finite (ZMod S.p)
  let := Fintype.ofFinite L
  filter_upwards [eventual_dvd (Module.finrank (ZMod S.p) L) Module.finrank_pos] with m hm
  obtain ⟨r,e⟩ := hm
  rw [e,iterateFrobenius_mul_apply]
  apply Function.iterate_fixed
  have hc := Module.card_eq_pow_finrank (K := ZMod S.p) (V := L)
  rw [ZMod.card] at hc
  rw [iterateFrobenius_def, ← hc]
  let y : L := ⟨x,IntermediateField.subset_adjoin _ _ rfl⟩
  exact congrArg Subtype.val (FiniteField.pow_card y)

open CategoryTheory.Limits MvPolynomial

private lemma eventual_poly (p : MvPolynomial ι S.k) :
    ∀ᶠ m in atTop, map (iterateFrobenius S.k S.p (Nat.factorial m)) p = p := by
  induction p using MvPolynomial.induction_on with
  | C x => exact (eventual_elem x).mono fun _ h => by rw [map_C,h]
  | add _ _ h k => exact (h.and k).mono fun _ e => by rw [map_add,e.1,e.2]
  | mul_X _ _ h => exact h.mono fun _ e => by rw [map_mul,e,map_X]

private lemma eventual_ideal {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (J : ℕ → Ideal R)
    (h : ∀ x ∈ I, ∀ᶠ m in atTop, x ∈ J m) :
    ∀ᶠ m in atTop, I ≤ J m := by
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian I
  subst I
  change ∀ᶠ m in atTop, Ideal.span (t : Set R) ≤ J m
  simp_rw [Ideal.span_le, Set.subset_def]
  exact (eventually_all_finite t.finite_toSet).mpr fun x hx =>
    h x (Ideal.subset_span hx)

open PSpace

private lemma eventual_vanish (a : (special X).X ⟶ PSpace ι)
    (p : MvPolynomial ι S.k) (h : (prod.lift (special X).π a).rawMap (poly p) = 0) :
    ∀ᶠ m in atTop,
      (prod.lift (special X).π (absF X (Nat.factorial m) ≫ a)).rawMap (poly p) = 0 := by
  filter_upwards [eventual_poly p] with m hm
  rw [← hm, poly_map, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,
    prod.lift_map, Category.comp_id, ← Scheme.iterateFrobenius_Sp,
    Scheme.iterateFrobenius_naturality, ← absF, ← prod.comp_lift,
    Scheme.Hom.comp_rawMap,RingHom.comp_apply,h,map_zero]
  exact (special X).natCast_zero S.p (CharP.cast_eq_zero _ _)

variable [IsProjective X.π]

lemma eventual_exists [Finite ι] {a : (special X).X ⟶ PSpace ι}
    (ha : Embeds (special X) a) :
    ∀ᶠ m in atTop, ∃ f, Coord (Nat.factorial m) f a := by
  let I (b : (special X).X ⟶ PSpace ι) : Ideal (MvPolynomial ι S.k) :=
    RingHom.ker ((prod.lift (special X).π b).rawMap.comp poly)
  filter_upwards [eventual_ideal (I a) (fun m => I (absF X m.factorial ≫ a))
    (fun p hp => eventual_vanish a p hp)] with m hm
  have : IsClosedImmersion (prod.lift (special X).π a) := ha.closed
  obtain ⟨f,hf⟩ := (lift_iff (prod.lift (special X).π a)
    (prod.lift (special X).π (absF X m.factorial ≫ a))).mpr
      fun p hp => hm (show p ∈ I a from hp.2)
  have h₁ := hf =≫ prod.fst
  have h₂ := hf =≫ prod.snd
  rw [Category.assoc,prod.lift_fst,prod.lift_fst] at h₁
  rw [Category.assoc,prod.lift_snd,prod.lift_snd] at h₂
  exact ⟨CategoryTheory.End.of ⟨f,h₁⟩, h₂⟩

lemma exists_simultaneous (X : SchFT S.O) [IsProjective X.π] :
    ∃ f : ℕ → SpecEnd X, ∀ (ι : Type) (_ : Finite ι) (b : (special X).X ⟶ PSpace ι),
      ∀ᶠ m in atTop, Coord m.factorial (f m) b := by
  classical
  obtain ⟨ι,_,a,ha⟩ := exists_embeds (special X)
  refine ⟨fun m => if h : ∃ f, Coord m.factorial f a then h.choose else 1,
    fun κ _ b => ?_⟩
  filter_upwards [eventual_exists (ha.combine_left b)] with m hm
  obtain ⟨f,hf⟩ := hm
  rw [coord_combine] at hf
  have he : ∃ f, Coord m.factorial f a := ⟨f,hf.1⟩
  rw [dite_eq_left he, he.choose_spec.unique ha hf.1]
  exact hf.2

/-- Synchronized Frobenius at m (exponent m!). -/
def syn (X : SchFT S.O) [IsProjective X.π] (m : ℕ) : SpecEnd X :=
  (exists_simultaneous X).choose m

lemma syn_coord [Finite ι] (a : (special X).X ⟶ PSpace ι) :
    ∀ᶠ m in atTop, Coord m.factorial (syn X m) a :=
  (exists_simultaneous X).choose_spec ι inferInstance a

lemma syn_P (S : Setting) (ι : Type) [Finite ι] :
    ∀ᶠ m in atTop, syn (S.space ι) m = PEnd S ι m.factorial :=
  (syn_coord (spaceCoord S ι)).mono fun _ h => h.unique space_embeds coordP

lemma syn_framed (X : SchFT S.O) [IsProjective X.π] :
    ∀ᶠ m in atTop, Framed m.factorial (syn X m) := by
  obtain ⟨ι,fin,a,ha⟩ := exists_embeds X
  exact (syn_coord (proj X a)).mono fun _ h => ⟨ι,fin,a,ha,h⟩

lemma Coordinate.syn_pow {n : ℕ} {f : SpecEnd X} (h : Coordinate n f)
    (hn : 0 < n) :
    ∀ᶠ m in atTop, ∃ r > 0, m.factorial = n*r ∧ syn X m = f^r := by
  obtain ⟨ι,_,a,ha,h⟩ := h
  filter_upwards [eventual_dvd n hn, syn_coord a] with m hm hsyn
  obtain ⟨r,e⟩ := hm
  have pos := Nat.factorial_pos m
  rw [e] at hsyn pos
  exact ⟨r,pos_of_mul_pos_right pos hn.le,e,hsyn.unique ha (h.pow r)⟩

lemma Coordinate.exists_framed {n : ℕ} {f : SpecEnd X} (h : Coordinate n f)
    (hn : 0 < n) :
    ∃ r > 0, Framed (n*r) (f^r) := by
  obtain ⟨m,hf,r,hr,e,e'⟩ := ((syn_framed X).and (h.syn_pow hn)).exists
  rw [e,e'] at hf
  exact ⟨r,hr,hf⟩

lemma syn_nat [IsProjective Y.π] (u : special X ⟶ special Y) :
    ∀ᶠ m in atTop, syn X m ≫ u = u ≫ syn Y m := by
  obtain ⟨_,_,a,ha⟩ := exists_embeds (special Y)
  filter_upwards [syn_coord a,syn_coord (u.hom ≫ a)] with _ h g
  exact h.comm ha u g

end OAI.NumberTheory.Transcendence.Deep.Weil
