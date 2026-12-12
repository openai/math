module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelRepresent
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Translated-coordinate presentation of torsion

Given a marking satisfying the covering (product of ideals) condition,
and a suitable auxiliary point for translating:

* `tor_presentation`, `torsion_exists`: n-torsion is represented
  in the translated coordinate z by the product of monic
  linear factors given by the marked z-values.
* `euler_span`: product of the nonidentity z-values generates (n),
  via the cotangent at the identity.
* For admissible prime-power level n in residue characteristic q:
  we can align the marking so the first point specializes to zero.
  Then over a char-zero local domain in the ordinary case, its z-value
  is a totient-th root of q up to units (`euler_regular`).
* `match_torsion`: in characteristic dividing n, if the first point
  vanishes, the n-torsion polynomial doesn't even change under first
  order deformation (maintaining the vanishing), so we can match
  the torsion points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open AlgebraicGeometry
open ModelProof

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]


namespace Shift
open Polynomial

variable {n : ℕ} [NeZero n] {α : Mark n R} {B : α.E.Pt}

lemma z_congr {E E' : EC R} {P Q : E.Pt} {P' Q' : E'.Pt} (he : E = E')
    (hp : P.val = P'.val) (hq : Q.val = Q'.val) : z P Q = z P' Q' := by
  subst E'; rw [EC.Pt.ext hp,EC.Pt.ext hq]

omit [NeZero n] in
lemma Good.ext' {E E' : EC R} {P Q : E.Pt} {P' Q' : E'.Pt} (h : Good n P)
    (he : E = E') (hp : P.val = P'.val) (hq : n • Q = 0) (hq' : n • Q' = 0)
    (hz : z P Q = z P' Q') : Q.val = Q'.val := by
  subst E'
  cases EC.Pt.ext hp
  exact congrArg _ (h.ext hq hq' hz)

variable [Torsion]

def torZ {E : EC R} (n : ℕ) [NeZero n] (B : E.Pt) : Tor E n :=
  z (B.map (algebraMap R _)) (Tor.point E n)

lemma tor_ext {E : EC R} {B : E.Pt} (h : Good n B) (f g : Tor E n →+* S)
    (hc : f.comp (algebraMap R _) = g.comp (algebraMap R _))
    (hz : f (torZ n B) = g (torZ n B)) : f = g := by
  have hb := h.map (algebraMap R (Tor E n))
  rw [torZ,hb.map_z (Tor.killed ..), hb.map_z (Tor.killed ..)] at hz
  apply Tor.ext _ _ _ _ hc
  simp only [← EC.Pt.val_map]
  refine (hb.map f).ext' ?_ ?_ ?_ ?_ hz
  · rw [EC.map_map,EC.map_map,hc]
  · simp only [EC.Pt.val_map, Scheme.pt.map_map, hc]
  · rw [← EC.Pt.map_nsmul,Tor.killed,EC.Pt.map_zero]
  · rw [← EC.Pt.map_nsmul,Tor.killed,EC.Pt.map_zero]

lemma tor_surj {E : EC R} {B : E.Pt} (h : Good n B)
    [Algebra R S] (i : S →ₐ[R] Tor E n) (s : S) (hs : i s = torZ n B) :
    Function.Surjective i := by
  have hc : i.toRingHom.comp (algebraMap R _) = algebraMap R _ :=
    RingHom.ext i.commutes
  refine (RingHom.surjective_iff_epi_and_finite (f := CommRingCat.ofHom i.toRingHom)).mpr
    ⟨⟨fun f g he => ?_⟩, RingHom.Finite.of_comp_finite (f := algebraMap R S) ?_⟩
  · apply CommRingCat.hom_ext
    have hx := congrArg CommRingCat.Hom.hom he
    change f.hom.comp i.toRingHom = g.hom.comp i.toRingHom at hx
    apply tor_ext h
    · rw [← hc, ← RingHom.comp_assoc, ← RingHom.comp_assoc,hx]
    · rw [← hs]
      exact RingHom.congr_fun hx s
  · rw [CommRingCat.hom_ofHom,hc]
    exact RingHom.finite_algebraMap.mpr inferInstance

def polynomial (α : Mark n R) (B : α.E.Pt) : R[X] :=
  ∏ v : Vec n, (Polynomial.X - C (z B (α.mark v)))

omit [Torsion] in
lemma eval_polynomial (f : R →+* S) (x) :
    eval₂ f x (polynomial α B) = ∏ v : Vec n, (x - f (z B (α.mark v))) := by
  simp [polynomial, eval₂_finsetProd]


omit [Torsion] in
lemma eval_zero (ha : α.Covers) (h : Good n B) (f : R →+* S) (P) (hp : n • P = 0) :
    eval₂ f (z (B.map f) P) (polynomial α B) = 0 := by
  rw [eval_polynomial]
  have hx (v) := h.map_z (α.killed v) f
  simp_rw [hx]
  exact prod_zero (α := α.map f) (h.map f) (ha.map f) P hp
lemma tor_poly (ha : α.Covers) (h : Good n B) :
    eval₂ (algebraMap R _) (torZ n B) (polynomial α B) = 0 := by
  unfold torZ; exact eval_zero ha h _ _ (Tor.killed ..)

lemma tor_presentation (ha : α.Covers) (h : Good n B) :
    ∃ e : AdjoinRoot (polynomial α B) ≃ₐ[R] Tor α.E n,
      e (AdjoinRoot.root _) = torZ n B := by
  let f := AdjoinRoot.liftAlgHom (polynomial α B) (Algebra.ofId _ _) _ (tor_poly ha h)
  have hz : f (AdjoinRoot.root _) = torZ n B := AdjoinRoot.liftAlgHom_root ..
  have hm : (polynomial α B).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have := (AdjoinRoot.powerBasis' hm).finite
  have := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
  refine ⟨.ofBijective f (Module.bijective_of_surjective_of_rankAtStalk_eq (φ := f.toLinearMap)
    (tor_surj h f _ hz) ?_), hz⟩
  intro m hm'
  have : Nontrivial R := (Ideal.Quotient.mk m).domain_nontrivial
  rw [Tor.rank, Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    (AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim, polynomial,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [Vec, ZMod.card]

lemma tor_point {E : EC R} {B : E.Pt} (h : Good n B) (f : R →+* S) (g : Tor E n →+* S)
    (he : g.comp (algebraMap R _) = f) :
    ∃ P : (E.map f).Pt, n • P = 0 ∧ z (B.map f) P = g (torZ n B) := by
  subst f
  refine ⟨(Tor.point E n).map g,
    show n • (Tor.point E n).map g = 0 by rw [← EC.Pt.map_nsmul,Tor.killed, EC.Pt.map_zero],
    ?_⟩
  rw [torZ,(h.map _).map_z (Tor.killed E n), EC.Pt.map_map]
  rfl

lemma torsion_exists (ha : α.Covers) (h : Good n B) (r : R)
    (hr : ∏ v, (r - z B (α.mark v)) = 0) :
    ∃ P, n • P = 0 ∧ z B P = r := by
  obtain ⟨e,he⟩ := tor_presentation ha h
  let a := AdjoinRoot.liftAlgHom (polynomial α B) (Algebra.ofId R R) r (by
    rw [eval_polynomial]; exact hr)
  let g := a.comp e.symm.toAlgHom
  obtain ⟨P,hP,hz⟩ := tor_point h (RingHom.id _) g.toRingHom (RingHom.ext g.commutes)
  rw [EC.Pt.map_id,← he] at hz
  refine ⟨P,hP,hz.trans ?_⟩
  change a (e.symm (e _)) = r
  rw [AlgEquiv.symm_apply_apply]
  exact AdjoinRoot.liftAlgHom_root ..

/-! ## Euler product by cotangent at the identity -/

def euler (α : Mark n R) (B : α.E.Pt) : R :=
  ∏ v ∈ Finset.univ.erase (0 : Vec n), -z B (α.mark v)

omit [Torsion] in
lemma euler_map (h : Good n B) (f : R →+* S) :
    f (euler α B) = euler (α.map f) (B.map f) := by
  rw [euler,euler,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [map_neg,h.map_z (α.killed v)]
  rfl

omit [Torsion] in
lemma prod_sq (x : R) (hx : x ^ 2 = 0) :
    ∏ v, (x - z B (α.mark v)) = euler α B * x := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 0), map_zero,z_zero,sub_zero,euler]
  generalize Finset.univ.erase (0 : Vec n) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv,Finset.prod_insert hv, mul_assoc,ih]
    linear_combination (∏ v ∈ s, -z B (α.mark v)) * hx

omit [Torsion] in
lemma inf_eqIdeal (E : EC R) (x hx) :
    (E.infinitesimal x hx).eqIdeal 0 = Ideal.span {x} :=
  eq_of_forall_ge_iff fun I => by
    rw [EC.Pt.eqIdeal_le, EC.Pt.map_zero, EC.infinitesimal_map, EC.infinitesimal_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_le_iff_mem]

omit [Torsion] in
private lemma mulZeroOfSpan {a x y : R} (h : a*x=0) (he : Ideal.span {x} = Ideal.span {y}) :
    a*y=0 := by
  obtain ⟨z,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp he.ge
  rw [← mul_assoc,h,zero_mul]

lemma euler_ann (ha : α.Covers) (h : Good n B) (x : R) (hx : x ^ 2 = 0) :
    (n:R)*x = 0 ↔ euler α B * x = 0 := by
  constructor
  · intro hn
    let P := α.E.infinitesimal x hx
    have hp : n • P = 0 := by rw [EC.nsmul_infinitesimal,EC.infinitesimal_eq_zero]; exact hn
    have he : Ideal.span {z B P} = Ideal.span {x} :=
      (h.eqIdeal_zero hp).symm.trans (inf_eqIdeal ..)
    have hsq : z B P ^ 2 = 0 :=
      zero_dvd_iff.mp (hx ▸ pow_dvd_pow_of_dvd
        (Ideal.span_singleton_le_span_singleton.mp he.le) 2)
    apply mulZeroOfSpan _ he
    rw [← prod_sq _ hsq]
    exact prod_zero h ha P hp
  · intro he
    obtain ⟨P,hP,rfl⟩ := torsion_exists ha h x ((prod_sq _ hx).trans he)
    have hs := h.eqIdeal_zero hP
    obtain ⟨y,hy,hpy,_⟩ := P.exists_infinitesimal (Ideal.Quotient.mk (P.eqIdeal 0))
      Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, hs, Ideal.span_singleton_pow,hx]; simp)
      (by rw [(EC.Pt.eqIdeal_le P 0 _).mp le_rfl, EC.Pt.map_zero])
    rw [hpy,EC.nsmul_infinitesimal, EC.infinitesimal_eq_zero] at hP
    exact mulZeroOfSpan hP (by rw [← hs,hpy,inf_eqIdeal])

open DualNumber TrivSqZeroExt in
lemma euler_zero (ha : α.Covers) (h : Good n B) :
    (n:R)=0 ↔ euler α B = 0 := by
  let i := algebraMap R R[ε]
  have hx := euler_ann (ha.map i) (h.map i) ε (by rw [sq]; exact inr_mul_inr ..)
  rw [← euler_map h, ← map_natCast i] at hx
  have hc (r : R) : i r * ε = 0 ↔ r = 0 := by simp [i,TrivSqZeroExt.ext_iff]
  simpa only [hc] using hx

lemma euler_span (ha : α.Covers) (h : Good n B) :
    Ideal.span {(n:R)} = Ideal.span {euler α B} :=
  eq_of_forall_ge_iff fun I => by
    let f := Ideal.Quotient.mk I
    rw [Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem,
      ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      map_natCast,euler_map h]
    exact euler_zero (ha.map f) (h.map f)

lemma z_dvd_cast (ha : α.Covers) (h : Good n B) (v : Vec n) (hv : v ≠ 0) :
    z B (α.mark v) ∣ (n:R) :=
  dvd_trans
    (neg_dvd.mp (Finset.dvd_prod_of_mem (fun v => -z B (α.mark v))
      (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩)))
    (Ideal.span_singleton_le_span_singleton.mp (euler_span ha h).le)

omit [NeZero n] [Torsion] in
lemma Good.of_dvd {E : EC R} {B : E.Pt} (h : Good n B) {m : ℕ} (d : m ∣ n) :
    Good m B := by
  obtain ⟨a,rfl⟩ := d
  apply EC.Pt.isAff_of_field
  intro K _ f he
  apply (EC.Pt.IsAff.map h f).ne_zero
  rw [mul_comm,mul_smul,EC.Pt.map_nsmul,he,smul_zero]

omit [NeZero n] in
lemma first_dvd (ha : α.Admissible) (h : Good n B) {m : ℕ} (hm : 1 < m) (d : m ∣ n) :
    z B (α.mark (Vec.e 0)) ∣ (m:R) := by
  have : Fact (1 < m) := ⟨hm⟩
  refine dvd_trans ?_ (z_dvd_cast (ha d) (h.of_dvd d) (Vec.e 0)
    (fun he => one_ne_zero (show (1 : ZMod m) = 0 by simpa only [Vec.e,Pi.single_eq_same,Pi.zero_apply] using congrFun he 0)))
  rw [Mark.restrict_mark, Vec.inc_e,map_nsmul]
  exact_mod_cast h.z_dvd (α.killed (Vec.e 0)) (↑(n/m))

lemma euler_ker {k : Type} [Field k] {α : Mark n k} {B : α.E.Pt}
    (ha : α.Covers) (h : Good n B) (hz : (n:k)=0) :
    ∃ v : Vec n, v ≠ 0 ∧ α.mark v = 0 :=
  let ⟨v,hv,he⟩ := Finset.prod_eq_zero_iff.mp ((euler_zero ha h).mp hz)
  ⟨v,(Finset.mem_erase.mp hv).1,h.ext (α.killed v) (smul_zero n) (by simpa using he)⟩

variable {q k : ℕ} [Fact q.Prime]

omit [Torsion] in
private lemma primitive_iff (hn : n = q ^ (k+1)) (x : ZMod n) :
    q ^ k • x ≠ 0 ↔ IsUnit x := by
  have hq := Fact.out (p := q.Prime)
  have hp : 0 < q ^ k := pow_pos hq.pos _
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod n)=x := ⟨_,ZMod.natCast_zmod_val x⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, Ne,ZMod.natCast_eq_zero_iff,ZMod.isUnit_iff_coprime,
    hn, Nat.coprime_pow_right_iff (Nat.succ_pos _), pow_succ,
    Nat.mul_dvd_mul_iff_left hp, Nat.coprime_comm, hq.coprime_iff_not_dvd]

open scoped Matrix

omit [Torsion] in
private lemma primitive_matrix (hn : n = q ^ (k+1)) (v : Vec n) (hv : q ^ k • v ≠ 0) :
    ∃ g : GL (Fin 2) (ZMod n), g.val *ᵥ Vec.e 0 = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hu := (primitive_iff hn (v i)).mp hi
  let a := !![v 0,-(Vec.e 1 : Vec n) i; v 1, Vec.e 0 i]
  have ha : IsUnit a := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two_of]
    fin_cases i <;> simpa [Vec.e] using hu
  use ha.unit
  ext j
  fin_cases j <;> simp [a,Vec.e]

lemma align_kernel (ha : α.Admissible) (h : Good n B) (hn : n = q ^ (k+1))
    {L : Type} [Field L] (r : R →+* L) (hz : (q:L)=0) :
    ∃ g : GL (Fin 2) (ZMod n), ((α.change g).mark (Vec.e 0)).map r = 0 := by
  have hb := ha.map r
  have d : q ∣ n := hn ▸ dvd_pow_self _ (Nat.succ_ne_zero _)
  have d' : q ^ k ∣ n := hn ▸ pow_dvd_pow q k.le_succ
  obtain ⟨v,hv,hk⟩ := euler_ker (hb d) ((h.map r).of_dvd d) hz
  obtain ⟨w,rfl⟩ := Vec.reduce_surjective d v
  have hw := (map_ne_zero_iff _ (Vec.inc_injective d)).mpr hv
  have hdiv : n / q = q ^ k := by rw [hn,pow_succ,Nat.mul_div_cancel _ (NeZero.pos q)]
  rw [Vec.inc_reduce,hdiv] at hw
  rw [Mark.restrict_mark_reduce,hdiv] at hk
  obtain ⟨u,hu⟩ := (hb d').onto _ hk
  have hwu : q ^ k • (w - Vec.inc d' u) ≠ 0 := by
    rwa [smul_sub, ← map_nsmul, Vec.order,map_zero,sub_zero]
  obtain ⟨g,hg⟩ := primitive_matrix hn _ hwu
  refine ⟨g,?_⟩
  change (α.map r).mark (g.val *ᵥ Vec.e 0) = 0
  rw [hg, map_sub, ← Mark.restrict_mark, hu,sub_self]

omit [Torsion] in
lemma ordinary_kernel {L : Type} [Field L] {α : Mark n L}
    (ha : α.Admissible) (hn : n = q ^ (k+1))
    (ord : ∃ P : α.E.Pt, P ≠ 0 ∧ q • P = 0) (h0 : α.mark (Vec.e 0) = 0)
    (v : Vec n) : α.mark v = 0 ↔ v 1 = 0 := by
  have d : q ∣ n := hn ▸ dvd_pow_self _ (Nat.succ_ne_zero _)
  have h1 : q ^ k • α.mark (Vec.e 1) ≠ 0 := by
    intro h1
    obtain ⟨P,hP,hq⟩ := ord
    obtain ⟨w,rfl⟩ := (ha d).onto P hq
    obtain ⟨w,rfl⟩ := Vec.reduce_surjective d w
    have hd : n / q = q ^ k := by rw [hn,pow_succ,Nat.mul_div_cancel _ (NeZero.pos q)]
    exact hP (by
      rw [Mark.restrict_mark_reduce,hd,Vec.map_apply,h0,smul_zero,zero_add,
        smul_comm,h1,smul_zero])
  have hord : addOrderOf (α.mark (Vec.e 1)) = n :=
    (addOrderOf_eq_prime_pow h1 ((congrArg (· • _) hn.symm).trans (α.killed _))).trans hn.symm
  rw [Vec.map_apply,h0, smul_zero,zero_add, ← addOrderOf_dvd_iff_nsmul_eq_zero,hord,
    ← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]

section

variable [IsDomain R]

lemma euler_primitive [CharZero R] (ha : α.Admissible) (h : Good n B)
    (hn : n = q ^ (k+1)) :
    Associated (∏ v : Vec n with q ^ k • v ≠ 0, -z B (α.mark v)) (q:R) := by
  have d : q ^ k ∣ n := hn ▸ pow_dvd_pow q k.le_succ
  apply Associated.of_mul_right _ (Ideal.span_singleton_eq_span_singleton.mp
    (euler_span (ha d) (h.of_dvd d)).symm)
  · intro hz
    have := (euler_zero (ha d) (h.of_dvd d)).mpr hz
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _)) this
  have hl : euler (α.restrict d) B =
      ∏ v ∈ Finset.univ.erase (0 : Vec n) with q ^ k • v = 0, -z B (α.mark v) := by
    unfold euler
    refine Finset.prod_bij (fun v _ => Vec.inc d v) ?_
      (fun _ _ _ _ hv => Vec.inc_injective d hv) ?_ (fun _ _ => rfl)
    · intro v hv
      rw [Finset.mem_filter, ← Vec.mem_range_inc d, Finset.mem_erase,
        map_ne_zero_iff _ (Vec.inc_injective d)]
      exact ⟨⟨(Finset.mem_erase.mp hv).1,Finset.mem_univ _⟩,⟨v,rfl⟩⟩
    · intro v hv
      rw [Finset.mem_filter, ← Vec.mem_range_inc d, Finset.mem_erase] at hv
      obtain ⟨⟨hv,_⟩,w,rfl⟩ := hv
      exact ⟨w,Finset.mem_erase.mpr ⟨fun hw => hv (by rw [hw,map_zero]),Finset.mem_univ _⟩,rfl⟩
  have he : Finset.univ.filter (fun v : Vec n => q ^ k • v ≠ 0) =
      (Finset.univ.erase 0).filter (fun v : Vec n => ¬ q ^ k • v = 0) := by
    ext v; by_cases hv : v = 0 <;> simp [hv]
  rw [mul_comm,hl,he,Finset.prod_filter_mul_prod_filter_not,
    ← Nat.cast_mul, ← pow_succ', ← hn]
  exact Ideal.span_singleton_eq_span_singleton.mp (euler_span ha.covers h).symm

omit [NeZero n] [IsDomain R] [Torsion] in
lemma z_dvd_zsmul (h : Good n B) (v : Vec n) (a : ZMod n) :
    z B (α.mark v) ∣ z B (α.mark (a • v)) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective a
  rw [Int.cast_smul_eq_zsmul,map_zsmul]
  exact h.z_dvd (α.killed v) _

omit [NeZero n] [Torsion] in
lemma z_unit (h : Good n B) (v : Vec n) (a : (ZMod n)ˣ) :
    Associated (-z B (α.mark ((a : ZMod n) • v))) (z B (α.mark v)) :=
  associated_of_dvd_dvd
    (neg_dvd.mpr (by simpa [smul_smul] using z_dvd_zsmul h ((a : ZMod n) • v) a⁻¹.val))
    (dvd_neg.mpr (z_dvd_zsmul h v _))

omit [Torsion] in
lemma primitive_line (hn : n = q ^ (k+1)) (v : Vec n) (hv : q ^ k • v ≠ 0) (hv1 : v 1 = 0) :
    ∃ a : (ZMod n)ˣ, a.val • Vec.e 0 = v := by
  have hu : IsUnit (v 0) := (primitive_iff hn _).mp fun he =>
    hv (funext (by
      intro i
      fin_cases i
      · exact he
      · simp [hv1]))
  exact ⟨hu.unit, by simpa [hv1] using Vec.decomp v⟩
omit [Torsion] in
lemma primitive_card (hn : n = q ^ (k+1)) :
    (Finset.univ.filter (fun v : Vec n => q ^ k • v ≠ 0 ∧ v 1 = 0)).card = n.totient := by
  rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => a.val • Vec.e 0) ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => (primitive_iff hn _).mpr a.isUnit
      (by simpa [Vec.e] using congrFun he 0), by simp [Vec.e]⟩
  · intro a _ b _ he
    exact Units.ext (by simpa [Vec.e] using congrFun he 0)
  · intro v hv
    obtain ⟨_,hv,h1⟩ := Finset.mem_filter.mp hv
    obtain ⟨a,ha⟩ := primitive_line hn v hv h1
    exact ⟨a,Finset.mem_univ _,ha⟩

lemma euler_regular [CharZero R] (ha : α.Admissible) (h : Good n B)
    (hn : n = q ^ (k+1)) {L : Type} [Field L] (r : R →+* L) [IsLocalHom r]
    (ord : ∃ P : (α.E.map r).Pt, P ≠ 0 ∧ q • P = 0)
    (h0 : (α.mark (Vec.e 0)).map r = 0) :
    Associated (q:R) (z B (α.mark (Vec.e 0)) ^ n.totient) := by
  refine (euler_primitive ha h hn).symm.trans ?_
  rw [← primitive_card hn, ← Finset.prod_const,
    ← Finset.filter_filter, Finset.prod_filter (p := fun v : Vec n => v 1 = 0)]
  apply Associated.prod
  intro v hv
  split_ifs with h1
  · obtain ⟨a,rfl⟩ := primitive_line hn v (Finset.mem_filter.mp hv).2 h1
    exact z_unit h _ a
  · rw [associated_one_iff_isUnit]
    apply IsUnit.neg
    rw [← isUnit_map_iff r,
      h.map_z (α.killed v), isUnit_iff_ne_zero]
    intro hz
    apply h1
    apply (ordinary_kernel (ha.map r) hn ord h0 v).mp
    exact (h.map r).ext ((α.map r).killed v) (smul_zero n) (by rw [z_zero]; exact hz)

end
end Shift

/-! ## Infinitesimal compatibility of torsion -/

namespace Shift

private lemma pow_compatible {n : ℕ} (hn : (n:R)=0)
    (ρ : R →+* S) (hρ : RingHom.ker ρ ^ 2 = ⊥) {x y : R} (he : ρ x = ρ y) :
    x ^ n = y ^ n := by
  have h : (x-y)^2 = 0 := by
    rw [← Ideal.mem_bot, ← hρ]
    exact Ideal.pow_mem_pow (RingHom.mem_ker.mpr (by rw [map_sub,he,sub_self])) _
  simpa [Polynomial.derivative_X_pow, hn] using
    Polynomial.eval_add_of_sq_eq_zero (Polynomial.X ^ n) y _ h

variable {n : ℕ} [NeZero n] {α : Mark n R} {B : α.E.Pt}

lemma prod_first_zero (h : α.mark (Vec.e 0) = 0) (x : R) :
    ∏ v, (x - z B (α.mark v)) =
      ∏ b : ZMod n, (x - z B (α.mark ![0,b])) ^ n := by
  rw [← (finTwoArrowEquiv _).symm.prod_comp (fun v => x - z B (α.mark v)),
    Fintype.prod_prod_type_right]
  apply Finset.prod_congr rfl
  intro b _
  rw [show (_:R) ^ n = ∏ _a : ZMod n, (x - z B (α.mark ![0,b])) by simp [ZMod.card]]
  apply Finset.prod_congr rfl
  intro a _
  rw [Vec.map_apply _ ((finTwoArrowEquiv _).symm _),Vec.map_apply _ ![0,b],h,
    smul_zero,smul_zero]
  rfl

lemma match_torsion [Torsion] (ha : α.Covers) (h : Good n B)
    (f g : R →+* S) (ρ : S →+* T) (hρ : RingHom.ker ρ ^ 2 = ⊥) (he : ρ.comp f = ρ.comp g)
    (hn : (n:S)=0)
    (hf : (α.map f).mark (Vec.e 0) = 0) (hg : (α.map g).mark (Vec.e 0) = 0)
    (P : (α.E.map f).Pt) (hP : n • P = 0) :
    ∃ Q : (α.E.map g).Pt, n • Q = 0 ∧ P.val.map ρ = Q.val.map ρ := by
  have hz (x : S) :
      (∏ v, (x - z (B.map f) ((α.map f).mark v))) =
      ∏ v, (x - z (B.map g) ((α.map g).mark v)) := by
    rw [prod_first_zero hf,prod_first_zero hg]
    refine Finset.prod_congr rfl (fun b _ => pow_compatible hn ρ hρ ?_)
    rw [Mark.map_mark, Mark.map_mark, ← h.map_z (α.killed _), ← h.map_z (α.killed _),
      map_sub,map_sub, ← RingHom.comp_apply, ← RingHom.comp_apply, he]
  obtain ⟨Q,hQ,hzq⟩ := torsion_exists (ha.map g) (h.map g) (z (B.map f) P)
    (by rw [← hz]; exact prod_zero (α := α.map f) (h.map f) (ha.map f) P hP)
  refine ⟨Q,hQ, ?_⟩
  rw [← EC.Pt.val_map, ← EC.Pt.val_map]
  refine ((h.map f).map ρ).ext' (P' := (B.map g).map ρ) ?_ ?_ ?_ ?_ ?_
  · rw [EC.map_map,EC.map_map,he]
  · simp only [EC.Pt.val_map,Scheme.pt.map_map,he]
  · rw [← EC.Pt.map_nsmul,hP,EC.Pt.map_zero]
  · rw [← EC.Pt.map_nsmul,hQ,EC.Pt.map_zero]
  · rw [← (h.map f).map_z hP, ← (h.map g).map_z hQ,hzq]

end Shift
end OAI.NumberTheory.Transcendence.Modularity.LLC
