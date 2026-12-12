module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelAdmissible
public import OAI.NumberTheory.Transcendence.Modularity.EC.MapFiber
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelTateForm
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# Representability of interior moduli

With an auxiliary neat level d (4 or 5 dividing the marking level m),
inverting d on the base:

* Admissibility is closed. The functor of admissible markings on a given
  elliptic curve is representable by a finite scheme.
* Thus by normal form we get an affine scheme representing isomorphism
  classes of admissible marked curves; isomorphisms are unique.
* This scheme is finite and surjective over the affine j-line and
  GL₂(ℤ/m) acts transitively on geometric fibers. Thus coheights agree,
  universally. And all markings over algebraically closed fields
  surjecting onto m-torsion are admissible.

For the first result we don't need the auxiliary level.
Input here: EC torsion facts (`ModelProof.Torsion`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open AlgebraicGeometry
open ModelProof

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]


namespace ModelProof

abbrev Tor (E : EC R) (n : ℕ) : Type := (n : E.End).FiberAlg 0

variable [Torsion] (E : EC R) (n : ℕ) [NeZero n]

scoped instance torFin : IsFinite (n : E.End).mor.hom :=
  (Torsion.degree E n).finite (pow_ne_zero _ (NeZero.ne n))
scoped instance torFlat : Flat (n : E.End).mor.hom :=
  (Torsion.degree E n).flat (pow_ne_zero _ (NeZero.ne n))

namespace Tor

lemma projective : Module.Projective R (Tor E n) := Module.Flat.projective_of_finitePresentation

lemma rank (p : PrimeSpectrum R) : Module.rankAtStalk (Tor E n) p = n^2 :=
  (Torsion.degree E n).fiberAlg_rank (pow_ne_zero _ (NeZero.ne n)) _ _

def point : (E.map (algebraMap R (Tor E n))).Pt := (n : E.End).fiberUniv 0

lemma killed : n • point E n = 0 := by
  simpa [point] using (n : E.End).fiberUniv_eq 0

lemma lift (i : R →+* S) {F : EC S} (h : E.map i = F) (P : F.Pt) (hP : n • P = 0) :
    ∃ f : Tor E n →+* S, f.comp (algebraMap R _) = i ∧
      (point E n).val.map f = P.val := by
  subst F
  exact ⟨(n : E.End).fiberEval 0 i P (by simpa), EC.Hom.fiberEval_comp ..,
    EC.Hom.fiberUniv_eval ..⟩

lemma ext (f g : Tor E n →+* S) (hb : f.comp (algebraMap R _) = g.comp (algebraMap R _))
    (hp : (point E n).val.map f = (point E n).val.map g) : f = g :=
  EC.Hom.fiberAlg_ext _ _ f g hb hp

end Tor
end ModelProof

open scoped TensorProduct

namespace ModelProof

def coeffIdeal (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A] (I : Ideal A) :
    Ideal R :=
  Ideal.span {r | ∃ l : A →ₗ[R] R, ∃ x ∈ I, l x = r}

open Algebra.TensorProduct in
lemma coeffIdeal_spec {A : Type} [CommRing A] [Algebra R A] [Module.Projective R A]
    (I : Ideal A) (f : R →+* S) :
    coeffIdeal R I ≤ RingHom.ker f ↔
      ∀ {T : Type} [CommRing T] (g : S →+* T) (j : A →+* T),
        j.comp (algebraMap R _) = g.comp f → I.map j = ⊥ := by
  rw [coeffIdeal, Ideal.span_le]
  constructor
  · intro h T _ g j he
    rw [← le_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    change j x = 0
    obtain ⟨s,hs⟩ := Module.Projective.out (R := R) (P := A)
    rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : f (s x a) = 0 := h ⟨(Finsupp.lapply a).comp s, x,hx,rfl⟩
    rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, he, RingHom.comp_apply,
      ha,map_zero,zero_mul]
  · rintro h _ ⟨l,x,hx,rfl⟩
    let := f.toAlgebra
    let j : A →ₐ[R] S ⊗[R] A := includeRight
    let g : S →ₐ[R] S ⊗[R] A := includeLeft
    have hz := Ideal.mem_map_of_mem j.toRingHom hx
    rw [h g.toRingHom j.toRingHom
      (RingHom.ext fun r => (j.commutes r).trans (g.commutes r).symm)] at hz
    change (1:S) ⊗ₜ[R] x = 0 at hz
    change algebraMap R S (l x) = 0
    simpa [Algebra.smul_def] using congrArg (TensorProduct.rid R S) (congrArg (l.lTensor S) hz)

end ModelProof

namespace Mark

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma ext_pair {α β : Mark n R} (he : α.E = β.E)
    (h : ∀ i, (α.mark (Vec.e i)).val = (β.mark (Vec.e i)).val) :
    α = β := by
  cases α; cases β; cases he
  exact congrArg _ (Vec.map_ext _ _ (fun i => EC.Pt.ext (h i)))

lemma coverIdeal_congr {α β : Mark n R} {P : α.E.Pt} {Q : β.E.Pt} (he : α = β)
    (h : P.val = Q.val) : α.coverIdeal P = β.coverIdeal Q := by
  subst β; rw [EC.Pt.ext h]

variable [Torsion]

def coversIdeal (α : Mark n R) : Ideal R :=
  coeffIdeal R ((α.map (algebraMap R (Tor α.E n))).coverIdeal (Tor.point α.E n))

lemma coversIdeal_spec (α : Mark n R) (f : R →+* S) :
    α.coversIdeal ≤ RingHom.ker f ↔ (α.map f).Covers := by
  have := Tor.projective α.E n
  rw [coversIdeal, coeffIdeal_spec]
  constructor
  · intro h T _ g P hP
    obtain ⟨j,hj,hp⟩ := Tor.lift α.E n (g.comp f) rfl P hP
    rw [← h g j hj, ← coverIdeal_map]
    exact coverIdeal_congr (by rw [map_map,map_map,hj]) hp.symm
  · intro h T _ g j hj
    have := h g
    rw [map_map, ← hj, ← map_map] at this
    rw [← coverIdeal_map]
    exact this _ (by rw [← EC.Pt.map_nsmul, Tor.killed, EC.Pt.map_zero])

def admissibleIdeal (α : Mark n R) : Ideal R :=
  ⨆ (m : ℕ) (_ : NeZero m) (d : m ∣ n), (α.restrict d).coversIdeal

omit [NeZero n] in
lemma admissibleIdeal_spec (α : Mark n R) (f : R →+* S) :
    α.admissibleIdeal ≤ RingHom.ker f ↔ (α.map f).Admissible := by
  simp only [admissibleIdeal, iSup_le_iff, coversIdeal_spec, map_restrict]
  rfl

variable (n)

lemma represent (E : EC R) :
    ∃ (A : CommRingCat) (i : R →+* A) (α : Mark n A),
      i.Finite ∧ E.map i = α.E ∧
      (∀ {S : Type} [CommRing S] (f g : A →+* S),
        f.comp i = g.comp i → α.map f = α.map g → f = g) ∧
      ∀ {S : Type} [CommRing S] (f : R →+* S) (β : Mark n S),
        E.map f = β.E → ∃ g, g.comp i = f ∧ α.map g = β := by
  let i := algebraMap R (Tor E n)
  let E' := E.map i
  let j := algebraMap (Tor E n) (Tor E' n)
  let p : Fin 2 → (E'.map j).Pt := ![(Tor.point E n).map j, Tor.point E' n]
  have hp (k : Fin 2) : n • p k = 0 := by
    fin_cases k
    · exact show n • (Tor.point E n).map j = 0 by
        rw [← EC.Pt.map_nsmul,Tor.killed,EC.Pt.map_zero]
    · exact Tor.killed E' n
  let α : Mark n (Tor E' n) := ⟨_, Vec.lift p hp⟩
  have ha (k) : α.mark (Vec.e k) = p k := Vec.lift_e p hp k
  refine ⟨CommRingCat.of (Tor E' n), j.comp i, α, .comp (RingHom.finite_algebraMap.mpr inferInstance)
    (RingHom.finite_algebraMap.mpr inferInstance), rfl, ?_, ?_⟩
  · intro S _ f g hb hm
    have hx (k) : (p k).val.map f = (p k).val.map g := by
      rw [← ha]
      exact congrArg (fun β : Mark n S => (β.mark (Vec.e k)).val) hm
    apply Tor.ext E' n _ _ _ (hx 1)
    apply Tor.ext E n _ _ hb
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map]
    exact hx 0
  · intro S _ f β hf
    obtain ⟨g,hg,h0⟩ := Tor.lift E n f hf _ (β.killed (Vec.e 0))
    have hg' : E'.map g = β.E := by rw [← hg] at hf; exact hf
    obtain ⟨j',hj,h1⟩ := Tor.lift E' n g hg' _ (β.killed (Vec.e 1))
    have hj' : j'.comp (j.comp i) = f := by rw [← RingHom.comp_assoc, hj]; exact hg
    refine ⟨j',hj',ext_pair (by rw [← hj'] at hf; exact hf) ?_⟩
    intro k
    rw [map_mark,ha]
    fin_cases k
    · rw [← hj, ← Scheme.pt.map_map] at h0
      exact h0
    · exact h1

variable {n}

lemma represent_point (E : EC R) (P : E.Pt) (v : Vec n) :
    ∃ (A : CommRingCat) (i : R →+* A) (α : Mark n A),
      i.Finite ∧ E.map i = α.E ∧ P.val.map i = (α.mark v).val ∧ α.Admissible ∧
      (∀ {S : Type} [CommRing S] (f g : A →+* S),
        f.comp i = g.comp i → α.map f = α.map g → f = g) ∧
      ∀ {S : Type} [CommRing S] (f : R →+* S) (β : Mark n S),
        E.map f = β.E → P.val.map f = (β.mark v).val → β.Admissible →
        ∃ g, g.comp i = f ∧ α.map g = β := by
  obtain ⟨A,i,α,hfin,he,hinj,hsur⟩ := represent n E
  let I := (P.mapTo i he).eqIdeal (α.mark v) ⊔ α.admissibleIdeal
  have hI {S : Type} [CommRing S] (f : A →+* S) :
      I ≤ RingHom.ker f ↔ P.val.map (f.comp i) = ((α.map f).mark v).val ∧
        (α.map f).Admissible := by
    unfold I
    rw [sup_le_iff, admissibleIdeal_spec, EC.Pt.eqIdeal_le_ker,
      EC.Pt.ext_iff, ← Scheme.pt.map_map]
    rfl
  let q := Ideal.Quotient.mk I
  obtain ⟨hp, had⟩ := (hI q).mp (by unfold q; rw [Ideal.mk_ker])
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine ⟨CommRingCat.of _, q.comp i, α.map q,
    .comp (.of_surjective _ hq) hfin, by rw [← EC.map_map,he]; rfl,
    hp,had, ?_,?_⟩
  · intro S _ f g hb hm
    rw [map_map,map_map] at hm
    exact (RingHom.cancel_right hq).mp (hinj _ _ hb hm)
  · intro S _ f β hf hp had
    obtain ⟨g,rfl,rfl⟩ := hsur f β hf
    have hg := (hI g).mpr ⟨hp,had⟩
    let l := Ideal.Quotient.lift I g (fun _ hx => hg hx)
    have hl : l.comp q = g := Ideal.Quotient.lift_comp_mk ..
    exact ⟨l, by rw [← RingHom.comp_assoc,hl], by rw [map_map,hl]⟩
end Mark

/-! ## Normal form charts -/

namespace ModelProof
open TNF

structure Chart where
  m : Lvl
  d : Aux
  dvd : d.n ∣ (m : ℕ)

instance (d : Aux) : NeZero d.n := ⟨((Nat.ofNat_pos).trans d.lt).ne'⟩

namespace Chart

lemma exists_of_good {m : Lvl} (h : m.Good R) :
    ∃ (d : Aux) (_ : d.n ∣ (m : ℕ)), IsUnit (d.n : R) := by
  obtain ⟨n,(rfl|rfl),hd,hu⟩ := h
  · exact ⟨.four,hd,hu⟩
  · exact ⟨.five,hd,hu⟩

variable (c : Chart)

lemma good (hu : IsUnit (c.d.n : R)) : c.m.Good R :=
  ⟨_, by cases c.d <;> decide,c.dvd,hu⟩

def baseVector : Vec c.m := Vec.inc c.dvd (Vec.e 0)

lemma killed (α : Mark c.m R) : c.d.n • α.mark c.baseVector = 0 :=
  (α.restrict c.dvd).killed _

lemma base_big_multiple [Torsion] (hu : IsUnit (c.d.n : R)) {α : Mark c.m R}
    (h : α.Admissible) (n : ℕ) (hn : ¬ c.d.n ∣ n) :
    (n • α.mark c.baseVector).IsAff := by
  have hx : n • (Vec.e 0 : Vec c.d.n) ≠ 0 := by
    intro hx
    apply hn
    simpa [nsmul_eq_mul,Vec.e,ZMod.natCast_eq_zero_iff] using congrFun hx 0
  have := (h.restrict c.dvd).full hu _ hx
  rw [map_nsmul] at this
  exact this

lemma big [Torsion] (hu : IsUnit (c.d.n : R)) {α : Mark c.m R}
    (h : α.Admissible) : Big (α.mark c.baseVector) :=
  ⟨by simpa using c.base_big_multiple hu h 1 (by cases c.d <;> decide),
    c.base_big_multiple hu h 2 (by cases c.d <;> decide),
    c.base_big_multiple hu h 3 (by cases c.d <;> decide)⟩

structure NormalAs (α : Mark c.m R) (x : Param c.d R) : Prop where
  curve : α.E = x.ec
  point : (α.mark c.baseVector).val = x.point.val

variable {c} {α β : Mark c.m R} {x y : Param c.d R}

lemma NormalAs.map (h : c.NormalAs α x) (f : R →+* S) :
    c.NormalAs (α.map f) (x.map f) :=
  ⟨by rw [Mark.map_E,h.curve,Param.map_ec],
   by rw [Mark.map_mark,EC.Pt.val_map,h.point, ← Param.map_point]; rfl⟩

lemma NormalAs.rigid (h : c.NormalAs α x) (h' : c.NormalAs β y) (e : α.Iso β) :
    x = y ∧ e.iso.c = 1 ∧ α = β := by
  obtain ⟨E,a⟩ := α
  obtain ⟨F,b⟩ := β
  have hE : E = x.ec := h.curve
  have hF : F = y.ec := h'.curve
  subst E F
  obtain ⟨rfl,he⟩ := x.unique e.iso
    (by rw [← EC.Pt.ext h.point, e.pt_mark]; exact EC.Pt.ext h'.point)
  refine ⟨rfl,he,Mark.ext rfl (fun v => ?_)⟩
  have he' : e.iso = EC.Iso.refl _ := EC.Iso.ext he
  rw [← e.pt_mark,he',EC.Iso.refl_pt]

lemma normalize [Torsion] (hu : IsUnit (c.d.n : R)) (h : α.Admissible) :
    ∃ β x, c.NormalAs β x ∧ Nonempty (α.Iso β) :=
  let ⟨x,e,he⟩ := Param.normalize (c.big hu h) (c.killed α)
  ⟨α.transport e,x, ⟨rfl,congrArg EC.Pt.val he⟩, ⟨α.isoTransport e⟩⟩

lemma unique_iso [Torsion] (hu : IsUnit (c.d.n : R)) (h : α.Admissible)
    (e f : α.Iso β) : e = f := by
  obtain ⟨γ,x,hx,⟨g⟩⟩ := normalize hu h
  have := (hx.rigid hx ((g.symm.trans e).trans (g.symm.trans f).symm)).2.1
  change (g.iso.c⁻¹ * e.iso.c) * (g.iso.c⁻¹ * f.iso.c)⁻¹ = 1 at this
  exact Mark.Iso.ext (EC.Iso.ext (mul_left_cancel (mul_inv_eq_one.mp this)))

/-! The base: finite j, away from d. -/

open Polynomial
variable (c)

abbrev JBase := Localization.Away (c.d.n : Polynomial ℤ)

def jVal : c.JBase := algebraMap (Polynomial ℤ) _ Polynomial.X

lemma junit : IsUnit (c.d.n : c.JBase) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (S := c.JBase)
    (c.d.n : Polynomial ℤ))

lemma of_j (hu : IsUnit (c.d.n : R)) (j : R) :
    ∃ f : c.JBase →+* R, f c.jVal = j := by
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) j
  exact ⟨IsLocalization.Away.lift (c.d.n : Polynomial ℤ) (g := g) (by simpa),
    (IsLocalization.Away.lift_eq ..).trans (eval₂_X ..)⟩

lemma j_ext (f g : c.JBase →+* R) (h : f c.jVal = g c.jVal) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (c.d.n : Polynomial ℤ))
  ext
  · exact RingHom.congr_fun (Subsingleton.elim _ _) _
  exact h

lemma param_base :
    ∃ (B : CommRingCat) (i : c.JBase →+* B) (x : Param c.d B),
      i.Finite ∧ i c.jVal = x.ec.j ∧
      (∀ {R : Type} [CommRing R] (f g : B →+* R), x.map f = x.map g → f = g) ∧
      ∀ {R : Type} [CommRing R] (_ : IsUnit (c.d.n : R)) (y : Param c.d R),
        ∃ f, x.map f = y := by
  let p := c.d.eqn (C c.jVal) Polynomial.X
  let i := AdjoinRoot.of p
  have he : c.d.eqn (i c.jVal) (AdjoinRoot.root p) = 0 := by
    have : (AdjoinRoot.mk p) (c.d.eqn (C c.jVal) Polynomial.X) = 0 :=
      AdjoinRoot.mk_self (f := p)
    rw [Aux.map_eqn, AdjoinRoot.mk_C] at this
    exact this
  let x := Param.mk _ (c.d.den_unit (by simpa using c.junit.map i) he)
  have hj : i c.jVal = x.ec.j := c.d.eqn_unique x.unit he x.eqn
  refine ⟨CommRingCat.of (AdjoinRoot p),i,x,?_,hj,?_,?_⟩
  · have hp := AdjoinRoot.powerBasis' (g := p) (c.d.monic _)
    exact RingHom.finite_algebraMap.mpr hp.finite
  · intro R _ f g hx
    refine AdjoinRoot.ringHom_ext (c.j_ext _ _ ?_) (congrArg Param.t hx)
    change f (i _) = g (i _)
    rw [hj,Param.map_j,Param.map_j,hx]
  · intro R _ hu y
    obtain ⟨f,hf⟩ := c.of_j hu y.ec.j
    have hy : eval₂ f y.t p = 0 := by
      change (eval₂RingHom f y.t) (c.d.eqn _ _) = 0
      rw [Aux.map_eqn]
      simpa [hf] using y.eqn
    exact ⟨AdjoinRoot.lift f y.t hy, Param.ext (AdjoinRoot.lift_root ..)⟩

structure Interior where
  A : CommRingCat
  jMap : c.JBase →+* A
  finite : jMap.Finite
  marking : Mark c.m A
  j_val : jMap c.jVal = marking.E.j
  adm : marking.Admissible
  parameter : Param c.d A
  normal : c.NormalAs marking parameter
  onto {R : Type} [CommRing R] (hu : IsUnit (c.d.n : R)) {α : Mark c.m R} :
    α.Admissible → ∃ f, Nonempty ((marking.map f).Iso α)
  inj {R : Type} [CommRing R] (f g : A →+* R) :
    (marking.map f).Iso (marking.map g) → f = g

lemma exists_interior [Torsion] : Nonempty c.Interior := by
  obtain ⟨B,i,x,ifin,ij,binj,bsur⟩ := c.param_base
  obtain ⟨A,j,m,jfin,je,jp,madm,minj,msur⟩ := Mark.represent_point x.ec x.point c.baseVector
  have hn : c.NormalAs m (x.map j) :=
    ⟨je.symm.trans (x.map_ec j), by rw [← jp, ← x.map_point]; rfl⟩
  refine ⟨⟨A,j.comp i,jfin.comp ifin,m,?_,madm,_,hn,?_,?_⟩⟩
  · rw [RingHom.comp_apply,ij,x.map_j,hn.curve]
  · intro R _ hu α hα
    obtain ⟨β,y,hy,⟨e⟩⟩ := normalize hu hα
    obtain ⟨f,rfl⟩ := bsur hu y
    obtain ⟨g,_,rfl⟩ := msur f β (by rw [hy.curve,x.map_ec])
      (by rw [hy.point,← x.map_point]; rfl) (hα.iso e)
    exact ⟨g,⟨e.symm⟩⟩
  · intro R _ f g e
    obtain ⟨h,_,hh⟩ := (hn.map f).rigid (hn.map g) e
    exact minj f g (binj _ _ h) hh

def interior [Torsion] : c.Interior :=
  Classical.choice c.exists_interior

open CategoryTheory ProjectiveLine

abbrev U : Scheme := Sp c.JBase

def inc : c.U ⟶ POne :=
  Sp.map (algebraMap ℤ[X] _) ≫ ofPoly ℤ 0

lemma inc_pt (x : c.U.pt R) :
    c.inc.pt x = POne.fin (x.toRingHom c.jVal) := by
  rw [inc, Scheme.pt.pt_comp, ← POne.fin_pt, Sp.map_pt, Sp.toRingHom_pt]
  rfl

instance : IsOpenImmersion c.inc := by
  have : IsOpenImmersion (Sp.map (algebraMap ℤ[X] c.JBase)) :=
    .of_isLocalization (c.d.n : ℤ[X])
  unfold inc
  infer_instance

lemma fin_inc (hu : IsUnit (c.d.n : R)) (j : R) :
    ∃ x, c.inc.pt x = POne.fin j :=
  let ⟨f,hf⟩ := c.of_j hu j
  ⟨Sp.pt f, by rw [inc_pt,Sp.toRingHom_pt,hf]⟩

variable {c}

namespace Interior
variable (D : c.Interior)

abbrev scheme : Scheme := Sp D.A

def j : D.scheme ⟶ c.U := Sp.map D.jMap

def absJ : D.scheme ⟶ POne := D.j ≫ c.inc

instance : IsFinite D.j :=
  (IsFinite.SpecMap_iff _).mpr D.finite

instance : LocallyOfFiniteType D.absJ := by unfold absJ; infer_instance

def mark (x : D.scheme.pt R) : Mark c.m R :=
  D.marking.map x.toRingHom

lemma mark_map (x : D.scheme.pt R) (f : R →+* S) :
    D.mark (x.map f) = (D.mark x).map f := by
  rw [mark,mark,Mark.map_map,Sp.toRingHom_map]

lemma mark_adm (x : D.scheme.pt R) : (D.mark x).Admissible := D.adm.map _

lemma mark_j (x : D.scheme.pt R) :
    D.absJ.pt x = POne.fin (D.mark x).E.j := by
  rw [absJ,Scheme.pt.pt_comp,inc_pt,j,Sp.map_pt,Sp.toRingHom_pt,RingHom.comp_apply,D.j_val]
  exact congrArg _ (WeierstrassCurve.map_j ..).symm

lemma mark_inj (x y : D.scheme.pt R) (e : (D.mark x).Iso (D.mark y)) : x = y :=
  Sp.ptEquiv.injective (D.inj _ _ e)

lemma mark_onto (hu : IsUnit (c.d.n : R)) {α : Mark c.m R} (ha : α.Admissible) :
    ∃ x, Nonempty ((D.mark x).Iso α) :=
  let ⟨f,hf⟩ := D.onto hu ha
  ⟨Sp.pt f, by rw [mark,Sp.toRingHom_pt]; exact hf⟩

lemma unit_ring : IsUnit (c.d.n : D.A) := by simpa using c.junit.map D.jMap

lemma unit (x : D.scheme.pt R) : IsUnit (c.d.n : R) := by
  simpa using D.unit_ring.map x.toRingHom


/-! ### Geometric fibers -/

variable {K : Type} [Field K] [IsAlgClosed K]

instance [Torsion] : Surjective D.j := by
  classical
  let t := genericPoint POne
  let L := AlgebraicClosure (POne.residueField t)
  let x : POne.pt L := (POne.ptRes t).map (algebraMap _ _)
  have hx : x.support = genericPoint POne :=
    (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes ..)
  have := POne.charZero_of_generic _ hx
  obtain ⟨a,ha⟩ := (POne.support_mem x).mp (hx.symm ▸ POne.generic_mem)
  have hm : IsUnit ((c.m : ℕ) : L) := (Nat.cast_ne_zero.mpr c.m.ne).isUnit
  obtain ⟨α,he,hfull⟩ := Mark.exists_full_tf hm ⟨WeierstrassCurve.ofJ a⟩
  obtain ⟨y,⟨e⟩⟩ := D.mark_onto (isUnit_of_dvd_unit (Nat.cast_dvd_cast c.dvd) hm)
    (hfull.admissible hm)
  have hj : D.absJ.pt y = x := by
    rw [mark_j,e.iso.j,he,ha]
    exact congrArg _ (WeierstrassCurve.ofJ_j a)
  rw [← hj,absJ,Scheme.pt.support_pt,Scheme.Hom.comp_apply] at hx
  refine ⟨fun z => ?_⟩
  have hspec : D.j y.support ⤳ z :=
    c.inc.isOpenEmbedding.isInducing.specializes_iff.mp (by rw [hx]; apply genericPoint_specializes)
  exact hspec.mem_closed D.j.isClosedMap.isClosed_range ⟨_,rfl⟩

lemma admit_onto [Torsion] (hu : IsUnit (c.d.n : K)) {α : Mark c.m K} (ha : α.Onto) :
    α.Admissible := by
  let D := c.interior
  obtain ⟨z,hz⟩ := c.fin_inc hu α.E.j
  obtain ⟨x,hx⟩ := D.j.ac_surjective z
  rw [← hx, ← Scheme.pt.pt_comp, ← absJ, mark_j, POne.fin_inj] at hz
  obtain ⟨e⟩ := (EC.j_iff _ _).mp hz
  obtain ⟨g,⟨e'⟩⟩ := (D.mark_adm x).onto.exists_iso_change ha e
  exact ((D.mark_adm x).change g).iso e'

lemma geom_deck (x y : D.scheme.pt K) (h : D.j.pt x = D.j.pt y) :
    ∃ g : D.scheme ⟶ D.scheme, g ≫ D.j = D.j ∧ g.pt x = y := by
  obtain ⟨e⟩ : Nonempty ((D.mark x).E.Iso (D.mark y).E) := (EC.j_iff _ _).mp (by
    rw [← POne.fin_inj, ← mark_j, ← mark_j, absJ, Scheme.pt.pt_comp, h, Scheme.pt.pt_comp])
  obtain ⟨u,⟨e'⟩⟩ := (D.mark_adm x).onto.exists_iso_change (D.mark_adm y).onto e
  obtain ⟨a,⟨ea⟩⟩ := D.onto D.unit_ring (D.adm.change u)
  refine ⟨Sp.map a, ?_, ?_⟩
  · rw [j,← Sp.map_comp]
    congr 1
    apply c.j_ext
    rw [RingHom.comp_apply, D.j_val]
    exact (WeierstrassCurve.map_j ..).symm.trans ea.iso.j
  · apply D.mark_inj
    rw [mark,Sp.map_pt,Sp.toRingHom_pt, ← Mark.map_map]
    exact (ea.map _).trans e'

variable {X' Z : Scheme} {p : X' ⟶ D.scheme} {j' : X' ⟶ Z} {g : Z ⟶ c.U}

lemma bc_geom (sq : IsPullback p j' D.j g) (x y : X'.pt K) (h : j'.pt x = j'.pt y) :
    ∃ u : X' ⟶ X', u ≫ j' = j' ∧ u.pt x = y := by
  obtain ⟨u,hu,he⟩ := D.geom_deck (p.pt x) (p.pt y)
    (by rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, sq.w, Scheme.pt.pt_comp, h,
      Scheme.pt.pt_comp])
  refine ⟨sq.lift (p ≫ u) j' (by rw [Category.assoc,hu,sq.w]), sq.lift_snd ..,
    sq.pt_ext ?_ ?_⟩
  · rw [← Scheme.pt.pt_comp, sq.lift_fst, Scheme.pt.pt_comp, he]
  · rw [← Scheme.pt.pt_comp, sq.lift_snd,h]

open Limits in
lemma bc_transitive (sq : IsPullback p j' D.j g) (x y : X') (h : j' x = j' y) :
    ∃ u : X' ⟶ X', u ≫ j' = j' ∧ u x = y := by
  obtain ⟨z,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  let P := pullback j' j'
  let k := AlgebraicClosure (P.residueField z)
  let t : P.pt k := (P.ptRes z).map (algebraMap _ _)
  have ht : t.support = z := (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes ..)
  obtain ⟨u,hu,he⟩ := D.bc_geom sq ((pullback.fst j' j').pt t) ((pullback.snd j' j').pt t)
    (by rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, pullback.condition])
  have he' := congrArg Scheme.pt.support he
  rw [Scheme.pt.support_pt,Scheme.pt.support_pt,Scheme.pt.support_pt,ht] at he'
  exact ⟨_,hu,he'⟩

lemma bc_coheight [Torsion] (sq : IsPullback p j' D.j g) (x : X') :
    Order.coheight (j' x) = Order.coheight x := by
  have := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  symm
  apply Order.coheight_eq_of_strictMono j' j'.strictMono_of_locallyQuasiFinite
  intro a b hb
  obtain ⟨b,rfl⟩ := j'.surjective b
  obtain ⟨a',hle,he⟩ := j'.isClosedMap.specializingMap (show j' b ⤳ j' a from hb.le)
  obtain ⟨u,hu,hea⟩ := D.bc_transitive sq a' a he
  have heb : j' (u b) = j' b := by rw [← Scheme.Hom.comp_apply, hu]
  have hn : ¬ u b ≤ a := fun h => hb.not_ge
    (heb ▸ Specializes.map h j'.continuous)
  refine ⟨u b,lt_of_le_not_ge ?_ hn, heb⟩
  rw [← hea]
  exact Specializes.map hle u.continuous

lemma coheight [Torsion] (x : D.scheme) :
    Order.coheight (D.j x) = Order.coheight x :=
  D.bc_coheight (p := 𝟙 _) (g := 𝟙 _) (.of_horiz_isIso ⟨by simp⟩) x

end Interior
end Chart
end ModelProof
end OAI.NumberTheory.Transcendence.Modularity.LLC
