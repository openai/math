module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelProduct
public import OAI.NumberTheory.Transcendence.Modularity.EC.LiftTheory
public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion

/-!
# Rigidity in full-level moduli

Torsion input proved by EC results. Infinitesimal parameters for the
interior model (input `EC.LiftTheory`, specifically the deformation
lemma `iso_of_torsion`).

Also: regularity at interior points in residue characteristic q on
base change to any DVR with uniformizer q. In particular applying
this to Witt vectors and descending, the global (over ℤ[1/d])
interior model is normal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open AlgebraicGeometry
open scoped Matrix

namespace ModelProof

scoped instance torsion : Torsion where
  degree := EC.Hom.natCast_hasDegree
  ac E _ h :=
    let ⟨b⟩ := E.torsion_basis h.ne_zero
    ⟨b.equivFun.symm.toAddEquiv⟩

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

section change

variable {m n : ℕ} {α β : Mark n R}

lemma equal_lifts (i : R →+* S) [IsLocalHom i] (hr : α.map i = β.map i)
    (hu : IsUnit (m:R)) (h : α.E = β.E)
    (he : ∀ v, (m • α.mark v).val = (m • β.mark v).val) :
    α = β := by
  cases α; cases β; cases h
  refine Mark.ext rfl fun v => congrArg EC.Pt.val ?_
  exact EC.Pt.eq_of_nsmul_local _ _ i hu (EC.Pt.ext (he v))
    (EC.Pt.ext (congrArg (fun γ : Mark n S => (γ.mark v).val) hr))

lemma equal_of_unit (i : R →+* S) [IsLocalHom i] (hr : α.map i = β.map i) (hu : IsUnit (n:R))
    (h : α.E = β.E) : α = β := equal_lifts i hr hu h fun v => by
      rw [α.killed, β.killed]
      exact congrArg (fun E : EC R => EC.Pt.val (0 : EC.Pt E)) h

lemma equal_of_restrict (i : R →+* S) [IsLocalHom i] (hr : α.map i = β.map i)
    (d : m ∣ n) (hu : IsUnit ((n/m : ℕ):R)) (he : α.restrict d = β.restrict d) :
    α = β :=
  equal_lifts i hr hu (by rw [← Mark.restrict_E α d, he]; rfl) fun v => by
    rw [← Mark.restrict_mark_reduce _ d, ← Mark.restrict_mark_reduce _ d]
    exact congrArg (fun γ : Mark m R => (γ.mark (Vec.reduce d v)).val) he

lemma change_injective (g) (he : α.change g = β.change g) : α = β := by
  simpa [Mark.change_change] using congrArg (fun γ : Mark n R => γ.change g⁻¹) he

end change

namespace Chart
open TNF

variable {c : Chart} {α β : Mark c.m R} {x y : Param c.d R}

lemma rigid_base (h : c.NormalAs α x) (h' : c.NormalAs β y)
    (e : α.E.Iso β.E) (he : e.pt (α.mark c.baseVector) = β.mark c.baseVector) :
    x = y := by
  obtain ⟨E,a⟩ := α
  obtain ⟨F,b⟩ := β
  have hE : E = x.ec := h.curve
  have hF : F = y.ec := h'.curve
  subst E F
  exact (x.unique e (by rw [← EC.Pt.ext h.point, he]; exact EC.Pt.ext h'.point)).1

lemma rigid_lift (h : c.NormalAs α x) (h' : c.NormalAs β y) (hu : IsUnit (c.d.n : R))
    (i : R →+* S) [IsLocalHom i] (hr : α.map i = β.map i) (hE : β.E.map i = α.E.map i)
    (e : α.E.Iso β.E) (he : e.mapTo i rfl hE = EC.Iso.refl _) :
    x = y := by
  refine rigid_base h h' e (EC.Pt.eq_of_nsmul_local _ _ i hu ?_ (EC.Pt.ext ?_))
  · rw [← map_nsmul, c.killed, c.killed, map_zero]
  · rw [EC.Pt.val_map, ← EC.Pt.val_mapTo _ _ hE, e.mapTo_pt i rfl hE, he, EC.Iso.refl_pt]
    exact congrArg (fun γ : Mark c.m S => (γ.mark c.baseVector).val) hr

namespace Interior

variable (D : c.Interior)

lemma inj_eq (f g : D.A →+* S) (h : D.marking.map f = D.marking.map g) :
    f = g := by
  apply D.inj; rw [h]; exact .refl _

lemma inj_t (f g : D.A →+* S) (i : S →+* T) [IsLocalHom i]
    (hu : IsUnit ((c.m : ℕ) : S)) (hr : i.comp f = i.comp g)
    (ht : f D.parameter.t = g D.parameter.t) :
    f = g :=
  D.inj_eq _ _ (equal_of_unit i (by rw [Mark.map_map, Mark.map_map, hr]) hu (by
    rw [(D.normal.map f).curve,(D.normal.map g).curve]
    exact congrArg Param.ec (Param.ext ht)))

abbrev B := D.marking.mark c.baseVector

lemma good {n : ℕ} (h : Nat.Coprime n c.d.n) : Shift.Good n D.B := by
  unfold Shift.Good
  rw [← two_smul ℕ, ← mul_smul]
  exact c.base_big_multiple D.unit_ring D.adm _ fun hd =>
    (not_le.mpr c.d.lt) (by have := Nat.le_of_dvd (by decide) (h.symm.dvd_of_dvd_mul_left hd); omega)

variable {n : ℕ} [NeZero n] (d : n ∣ (c.m : ℕ)) (u : GL (Fin 2) (ZMod n))

abbrev part := (D.marking.restrict d).change u

def z (i : Fin 2) := Shift.z D.B ((D.part d u).mark (Vec.e i))

lemma part_adm : (D.part d u).Admissible :=
  (D.adm.restrict d).change u

variable (hb : Shift.Good n D.B)
include hb

omit [NeZero n] in
lemma map_z (f : D.A →+* S) (i : Fin 2) :
    f (D.z d u i) =
      Shift.z (D.B.map f) (((D.part d u).map f).mark (Vec.e i)) :=
  hb.map_z ((D.part d u).killed _) f

omit [NeZero n] in
lemma z_zero (f : D.A →+* S) (i : Fin 2) :
    f (D.z d u i) = 0 ↔ ((D.part d u).map f).mark (Vec.e i) = 0 := by
  rw [map_z _ _ _ hb, ← Shift.z_zero (D.B.map f)]
  exact ⟨(hb.map f).ext (((D.part d u).map f).killed _) (smul_zero n),congrArg _⟩

lemma mate (f g : D.A →+* S) (ρ : S →+* T)
    (hρ : RingHom.ker ρ ^ 2 = ⊥) (hr : ρ.comp f = ρ.comp g)
    (hn : (n:S)=0)
    (hf : f (D.z d u 0) = 0) (hg : g (D.z d u 0) = 0)
    (P : (D.marking.E.map f).Pt) (hP : n • P = 0) :
    ∃ Q : (D.marking.E.map g).Pt, n • Q = 0 ∧ (Q.map ρ).val = (P.map ρ).val :=
  (Shift.match_torsion (D.part_adm d u).covers hb f g ρ hρ hr hn
    ((D.z_zero d u hb f 0).mp hf) ((D.z_zero d u hb g 0).mp hg) P hP).imp
      (fun _ => And.imp_right Eq.symm)

omit [NeZero n] in
lemma inj_z_param (f g : D.A →+* S) (ρ : S →+* T) [IsLocalHom ρ]
    (hr : ρ.comp f = ρ.comp g) (hu : IsUnit (((c.m : ℕ)/n : ℕ) : S))
    (hp : D.parameter.map f = D.parameter.map g)
    (hz : ∀ i, f (D.z d u i) = g (D.z d u i)) :
    f = g := by
  refine D.inj_eq f g (equal_of_restrict ρ (by rw [Mark.map_map,Mark.map_map,hr]) d hu
    (change_injective u ?_))
  have hE : D.marking.E.map f = D.marking.E.map g :=
    (D.normal.map f).curve.trans ((congrArg _ hp).trans (D.normal.map g).curve.symm)
  have hB : (D.B.map f).val = (D.B.map g).val :=
    (D.normal.map f).point.trans ((congrArg (fun x => (Param.point x).val) hp).trans
      (D.normal.map g).point.symm)
  change (D.part d u).map f = (D.part d u).map g
  refine Mark.ext_pair hE fun i => (hb.map f).ext' hE hB
    (((D.part d u).map f).killed _) (((D.part d u).map g).killed _) ?_
  rw [← D.map_z d u hb, ← D.map_z d u hb,hz]

end Interior
end Chart

/-! ## Infinitesimal parameters -/

namespace Chart.Interior

variable {c : Chart} (D : c.Interior) (q : Nat.Primes)
variable {k : Type} [Field k]

def RegularCase (x : D.A →+* k) : Prop :=
  c.m.depth q = 0 ∨ ∃ P : (D.marking.E.map x).Pt, P ≠ 0 ∧ (q:ℕ) • P = 0

/-- Infinitesimal test in two variables at the point x.
The first already vanishes at x; the second can be centered later. -/
structure Parameters (x : D.A →+* k) (a b : D.A) : Prop where
  zero : x a = 0
  divides : a ∣ ((q:ℕ):D.A)
  ext {S : Type} [CommRing S] [IsLocalRing S] (ρ : S →+* k) [IsLocalHom ρ]
    (hsur : Function.Surjective ρ) (hsq : RingHom.ker ρ ^ 2 = ⊥)
    (f g : D.A →+* S) (hr : ρ.comp f = ρ.comp g)
    (hf : f a = 0) (hg : g a = 0) (hb : f b = g b) : f = g
  ram {S : Type} [CommRing S] [IsDomain S] [CharZero S] (f : D.A →+* S)
    (ρ : S →+* k) [IsLocalHom ρ] (hr : ρ.comp f = x)
    (h : D.RegularCase q x) :
    Associated ((q:ℕ):S) (f a ^ Vol.ram q c.m)

lemma parameters_zero (x : D.A →+* k) (hz : ((q:ℕ):k)=0) (hn : c.m.depth q = 0) :
    D.Parameters q x (q:ℕ) D.parameter.t where
  zero := by simpa
  divides := dvd_refl _
  ext := by
    intro S _ _ ρ _ _ _ f g hr hf _ hb
    have hu : ¬ IsUnit ((q:ℕ):S) := by rw [← map_natCast f,hf]; exact not_isUnit_zero
    exact D.inj_t f g ρ ((Lvl.isUnit_of_residue hu).mpr (Lvl.depth_eq_zero.mp hn)) hr hb
  ram := by
    intro S _ _ _ f _ _ _ _
    rw [map_natCast, show Vol.ram q c.m = 1 from by
      change Nat.totient ((q:ℕ) ^ c.m.depth q) = 1
      simp [hn],pow_one]

variable [EC.LiftTheory]

lemma inj_z {n : ℕ} [NeZero n] (d : n ∣ (c.m : ℕ)) (u) (hb : Shift.Good n D.B)
    [IsLocalRing S] (f g : D.A →+* S) (ρ : S →+* T) [IsLocalHom ρ]
    (hsur : Function.Surjective ρ) (hsq : RingHom.ker ρ ^ 2 = ⊥)
    (hr : ρ.comp f = ρ.comp g) (hn : (n:S)=0)
    (hu : IsUnit (((c.m : ℕ)/n : ℕ) : S))
    (hf : f (D.z d u 0) = 0) (hg : g (D.z d u 0) = 0)
    (hz : f (D.z d u 1) = g (D.z d u 1)) :
    f = g := by
  have hm : (D.marking.map f).map ρ = (D.marking.map g).map ρ := by
    rw [Mark.map_map,Mark.map_map,hr]
  obtain ⟨e,he⟩ := EC.LiftTheory.iso_of_torsion ρ hsur hsq
    (by rw [← map_natCast ρ, hn,map_zero]) (NeZero.ne n)
    (D.marking.E.map f) (D.marking.E.map g) (congrArg Mark.E hm.symm) (by
      intro R _ j P hP
      refine D.mate d u hb (j.comp f) (j.comp g) _ ?_ ?_ ?_ ?_ ?_ P hP
      · rw [Ideal.mk_ker, ← Ideal.map_pow, hsq, Ideal.map_bot]
      · exact RingHom.ext fun a => Ideal.Quotient.eq.mpr (by
          rw [RingHom.comp_apply,RingHom.comp_apply, ← map_sub]
          exact Ideal.mem_map_of_mem j (RingHom.mem_ker.mpr
            ((map_sub ..).trans (sub_eq_zero.mpr (RingHom.congr_fun hr a)))))
      · rw [← map_natCast j, hn,map_zero]
      · rw [RingHom.comp_apply,hf,map_zero]
      · rw [RingHom.comp_apply,hg,map_zero])
  exact D.inj_z_param d u hb f g ρ hr hu
    (rigid_lift (D.normal.map f) (D.normal.map g) (by simpa using D.unit_ring.map f)
      ρ hm _ e he) (fun i => by fin_cases i; exact hf.trans hg.symm; exact hz)

lemma exists_parameters (x : D.A →+* k) (hz : ((q:ℕ):k)=0) :
    ∃ a b, D.Parameters q x a b := by
  by_cases h : c.m.depth q = 0
  · exact ⟨_,_,D.parameters_zero q x hz h⟩
  let n := (q:ℕ) ^ c.m.depth q
  obtain ⟨i,hi⟩ : ∃ i : ℕ, n = (q:ℕ) ^ (i+1) :=
    ⟨_,(congrArg ((q:ℕ) ^ ·) (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h))).symm⟩
  have : Fact ((q:ℕ).Prime) := ⟨q.prop⟩
  have d : n ∣ (c.m : ℕ) := Lvl.le_depth_iff.mp le_rfl
  have dq : (q:ℕ) ∣ n := dvd_pow_self _ h
  have dc : (q:ℕ).Coprime c.d.n :=
    q.prop.coprime_iff_not_dvd.mpr ((Lvl.isUnit_of_residue (q := q)
      (A := k) (hz ▸ not_isUnit_zero)).mp (by simpa using D.unit_ring.map x))
  have hb : Shift.Good n D.B := D.good (dc.pow_left _)
  obtain ⟨u,hu⟩ := Shift.align_kernel (D.adm.restrict d) hb hi x hz
  have hdvd : D.z d u 0 ∣ (q:ℕ) := Shift.first_dvd (D.part_adm d u) hb q.prop.one_lt dq
  have hx := (D.z_zero d u hb x 0).mpr hu
  refine ⟨_,D.z d u 1,hx,hdvd,?_,?_⟩
  · intro S _ _ ρ _ hsur hsq f g hr hf hg hz
    have hs : ((q:ℕ):S)=0 := by simpa [hf] using map_dvd f hdvd
    refine D.inj_z d u hb f g ρ hsur hsq hr ?_ ?_ hf hg hz
    · exact zero_dvd_iff.mp (hs ▸ Nat.cast_dvd_cast dq)
    · exact (Lvl.isUnit_of_residue (q := q) (hs ▸ not_isUnit_zero)).mpr
        (Nat.not_dvd_ordCompl q.prop c.m.ne)
  · rintro S _ _ _ f ρ _ rfl hord
    rw [D.map_z d u hb]
    refine Shift.euler_regular ((D.part_adm d u).map f) (hb.map f) hi ρ
      (hord.resolve_left h) ?_
    rw [Mark.map_mark, EC.Pt.map_map]
    exact hu

end Chart.Interior

/-! ## Spanning maximal ideal from infinitesimal rigidity -/

open IsLocalRing

variable {k : Type} [Field k]

lemma span_test [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    (i : R →+* S) (r : S →+* k) (hi : Function.Surjective (r.comp i))
    (I : Ideal S) (hI : I ≤ RingHom.ker r) (hm : maximalIdeal R ≤ I.comap i)
    (test : ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (ρ : T →+* k) [IsLocalHom ρ], Function.Surjective ρ → RingHom.ker ρ ^ 2 = ⊥ →
      ∀ (f g : S →+* T) [IsLocalHom f] [IsLocalHom g], ρ.comp f = ρ.comp g →
        f.comp i = g.comp i → I ≤ RingHom.ker f → I ≤ RingHom.ker g → f = g) :
    I = maximalIdeal S := by
  have hr : Function.Surjective r := Function.Surjective.of_comp hi
  rw [ker_eq_maximalIdeal r hr] at hI
  let J := I ⊔ maximalIdeal S ^ 2
  have hJ : J ≤ RingHom.ker r := by
    rw [ker_eq_maximalIdeal r hr]
    exact sup_le hI (Ideal.pow_le_self (by decide))
  let ρ := Ideal.Quotient.lift J r (fun _ hx => hJ hx)
  let f := Ideal.Quotient.mk J
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hρf : ρ.comp f = r := Ideal.Quotient.lift_comp_mk ..
  have hfJ : RingHom.ker f = J := Ideal.mk_ker
  have hIf : I ≤ RingHom.ker f := hfJ.symm ▸ le_sup_left
  have hρ : Function.Surjective ρ :=
    Function.Surjective.of_comp (show Function.Surjective (ρ ∘ f) from
      show Function.Surjective (ρ.comp f) by rwa [hρf])
  have hsq : RingHom.ker ρ ^ 2 = ⊥ := by
    rw [← Ideal.map_comap_of_surjective f hf (RingHom.ker ρ), show Ideal.comap f (RingHom.ker ρ) = RingHom.ker (ρ.comp f) by rfl, hρf,
      ker_eq_maximalIdeal _ hr, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,hfJ]
    exact le_sup_right
  have := ρ.domain_nontrivial
  have := IsLocalHom.of_surjective f hf
  have := IsLocalRing.of_surjective f hf
  have := IsLocalHom.of_surjective ρ hρ
  have hle : RingHom.ker (r.comp i) ≤ RingHom.ker (f.comp i) := by
    rw [ker_eq_maximalIdeal _ hi]
    exact hm.trans (Ideal.comap_mono hIf)
  let t := (r.comp i).liftOfSurjective hi ⟨_,hle⟩
  let g := t.comp r
  have hg : g.comp i = f.comp i := RingHom.liftOfSurjective_comp _ hi ⟨_,hle⟩
  have ht : ρ.comp t = RingHom.id _ :=
    (RingHom.cancel_right hi).mp (by
      rw [RingHom.id_comp]
      change ρ.comp (g.comp i) = _
      rw [hg,← RingHom.comp_assoc,hρf])
  have hg' : ρ.comp g = r := by rw [show g=t.comp r from rfl,← RingHom.comp_assoc,ht,
    RingHom.id_comp]
  have : IsLocalHom (ρ.comp g) := by rw [hg']; exact .of_surjective r hr
  have := isLocalHom_of_comp g ρ
  have hmg : maximalIdeal S ≤ RingHom.ker g := by
    rw [← ker_eq_maximalIdeal _ hr]
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg t (RingHom.mem_ker.mp hx)).trans (map_zero t))
  have he := test ρ hρ hsq f g (hρf.trans hg'.symm) hg.symm hIf (hI.trans hmg)
  rw [← he, hfJ] at hmg
  rw [show J = I ⊔ maximalIdeal S • maximalIdeal S by unfold J; rw [sq]; rfl] at hmg
  exact le_antisymm hI (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge hmg)

namespace Chart.Interior

open ModelSpec

lemma base_zero {q : Nat.Primes} [IsDomain R] [IsDiscreteValuationRing R]
    {r : R →+* k} (h : Base q r) : ((q:ℕ):k)=0 := by
  rw [← map_natCast r, ← RingHom.mem_ker, ker_eq_maximalIdeal r h.surjective, h.uniformizer]
  exact Ideal.mem_span_singleton_self _

variable [EC.LiftTheory] {c : Chart} (D : c.Interior) {q : Nat.Primes}
  [IsDomain R] [IsDiscreteValuationRing R]
  {r : R →+* k}

/-- Two parameters with ramification, at the fiber product with the base. -/
lemma two_parameters (h : Base q r) (x : D.A →+* k)
    [IsLocalRing S] [IsNoetherianRing S]
    (π : S →+* k) [IsLocalHom π]
    (i : R →+* S) (j : D.A →+* S)
    (hi : π.comp i = r) (hj : π.comp j = x)
    (ext : ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (f g : S →+* T) [IsLocalHom f] [IsLocalHom g],
      f.comp i = g.comp i → f.comp j = g.comp j → f = g) :
    ∃ a b : S, maximalIdeal S = Ideal.span {a,b} ∧
      ∀ [IsDomain S] [CharZero S], D.RegularCase q x →
        Associated ((q:ℕ):S) (a ^ Vol.ram q c.m) := by
  obtain ⟨a,b,hp⟩ := D.exists_parameters q x (base_zero h)
  obtain ⟨b',hb⟩ := h.surjective (x b)
  refine ⟨j a, j b - i b', ?_, hp.ram j π hj⟩
  symm
  rw [Ideal.span_insert]
  apply span_test i π (hi ▸ h.surjective)
  · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.mem_ker, map_sub, sub_eq_zero]
    simp only [← RingHom.comp_apply, hi, hj, hp.zero, hb, and_self]
  · rw [h.uniformizer, ← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast]
    exact le_sup_of_le_left (Ideal.span_singleton_le_span_singleton.mpr (by
      simpa using map_dvd j hp.divides))
  · intro T _ _ ρ _ hsur hsq f g _ _ hr hfg hf hg
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.mem_ker, map_sub, sub_eq_zero] at hf hg
    apply ext f g hfg
    refine hp.ext ρ hsur hsq _ _ ?_ hf.1 hg.1 ?_
    · rw [← RingHom.comp_assoc, ← RingHom.comp_assoc,hr]
    · exact hf.2.trans ((RingHom.congr_fun hfg b').trans hg.2.symm)

open CategoryTheory

set_option backward.isDefEq.respectTransparency false in
omit [EC.LiftTheory] [IsDomain R] [IsDiscreteValuationRing R] in
lemma closed {X : Scheme} (π : X ⟶ Sp R) [IsSeparated π] (x : X.pt k)
    (hr : Function.Surjective (π.pt x).toRingHom) :
    IsClosed ({x.support} : Set X) := by
  have : IsClosedImmersion (x.hom ≫ π) := by
    change IsClosedImmersion (π.pt x).hom
    rw [← Sp.pt_toRingHom (π.pt x)]
    exact IsClosedImmersion.spec_of_surjective _ hr
  have := IsClosedImmersion.of_comp x.hom π
  simpa [Scheme.pt.support] using
    x.hom.isClosedMap _ (isClosed_singleton (X := Sp k) (x := closedPoint k))

omit [EC.LiftTheory] in
lemma coheight_two (h : Base q r) (x : D.scheme.pt k) :
    Order.coheight (Fiber.point x r).support = 2 := by
  have : IsOpenImmersion (lineBase R c.inc) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (isPullback_lineBase _ _).flip inferInstance
  rw [← D.bc_coheight (Fiber.isPullback_xmap R D.j).flip,
    ← coheight_eq_of_isOpenImmersion (lineBase R c.inc),
    ← Scheme.Hom.comp_apply, ← Scheme.pt.support_pt]
  apply coheight_line_closed (IsDiscreteValuationRing.not_isField R)
  apply closed (ProjectiveLine.π _)
  rw [← Scheme.pt.pt_comp, ← lineBase_comp,lineBase_π,Fiber.snd_point,Sp.toRingHom_pt]
  exact h.surjective

instance : LocallyOfFiniteType (toZ D.scheme) := by
  rw [← comp_toZ D.absJ]
  infer_instance

abbrev O (x : D.scheme.pt k) (r : R →+* k) :=
    (Fiber D.scheme R).Os (Fiber.point x r).support

lemma parameters_O (h : Base q r) (x : D.scheme.pt k) :
    ∃ a b : D.O x r, maximalIdeal (D.O x r) = Ideal.span {a,b} ∧
      ∀ [IsDomain (D.O x r)] [CharZero (D.O x r)], D.RegularCase q x.toRingHom →
        Associated ((q:ℕ):D.O x r) (a ^ Vol.ram q c.m) := by
  let y := Fiber.point x r
  let z := (Fiber D.scheme R).ptOs y.support
  refine D.two_parameters h x.toRingHom y.evalOs
    ((Fiber.snd _ _).pt z).toRingHom ((Fiber.fst _ _).pt z).toRingHom ?_ ?_ ?_
  · rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, Scheme.pt.ptOs_map_evalOs]
    exact (congrArg Scheme.pt.toRingHom (Fiber.snd_point x r)).trans (Sp.toRingHom_pt _)
  · rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, Scheme.pt.ptOs_map_evalOs]
    exact congrArg Scheme.pt.toRingHom (Fiber.fst_point x r)
  · intro T _ _ f g _ _ hi hj
    apply Scheme.ptOs_map_injective
    apply Fiber.pt_ext
    · rw [← Sp.toRingHom_map, ← Sp.toRingHom_map, ← Scheme.pt.pt_map, ← Scheme.pt.pt_map] at hj
      exact Sp.ptEquiv.injective hj
    · rw [← Sp.toRingHom_map, ← Sp.toRingHom_map, ← Scheme.pt.pt_map, ← Scheme.pt.pt_map] at hi
      exact Sp.ptEquiv.injective hi

omit [EC.LiftTheory] in
lemma dimension_O (h : Base q r) (x : D.scheme.pt k) :
    ringKrullDim (D.O x r) = 2 :=
  (ringKrullDim_stalk_eq_coheight _).trans (by rw [D.coheight_two h x]; norm_cast)

lemma regular_O (h : Base q r) (x : D.scheme.pt k) :
    IsRegularLocalRing (D.O x r) := by
  obtain ⟨a,b,he,_⟩ := D.parameters_O h x
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [he,D.dimension_O h x]
  have hle : ((Ideal.span {a,b}).spanFinrank : ℕ∞) ≤ 2 :=
    (Submodule.spanFinrank_span_le_encard _).trans
      ((Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton,one_add_one_eq_two]))
  exact_mod_cast hle

end Chart.Interior

open CategoryTheory
open scoped nonZeroDivisors

/-! ## Normality -/

lemma normal_descent (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [IsDomain S] [IsIntegrallyClosed S] :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have hi := FaithfulSMul.algebraMap_injective R S
  have := hi.isDomain _
  refine ⟨this,(isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
  intro x hx
  have hf : Function.Injective (algebraMap R (FractionRing S)) := by
    rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
    exact (IsFractionRing.injective S _).comp hi
  let f : FractionRing R →ₐ[R] FractionRing S :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId _ _) hf
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (R := S) (hx.map f).tower_top
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj R⁰ x
  have hs : algebraMap R S a = y * algebraMap R S b := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul,hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← f.commutes, ← f.commutes, ← map_mul]
    exact congrArg _ hab.symm
  have hd : (b:R) ∣ a := by
    rw [← Ideal.mem_span_singleton,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {(b:R)}),
      Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton, hs]
    exact dvd_mul_left _ _
  obtain ⟨z,rfl⟩ := hd
  refine ⟨z,(IsLocalization.map_units (FractionRing R) b).mul_left_cancel ?_⟩
  rw [← map_mul,mul_comm _ x]
  exact hab.symm

variable {X Y : Scheme.{0}}

lemma normal_regular (x : X) [IsRegularLocalRing (X.Os x)] : Surface.NormalAt X x := by
  have := IsRegularLocalRing.isDomain (X.Os x)
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  exact ⟨inferInstance,inferInstance⟩

lemma normal_of_flat (f : Y ⟶ X) [Flat f] (y : Y) (h : Surface.NormalAt Y y) :
    Surface.NormalAt X (f y) := by
  obtain ⟨_,_⟩ := h
  let := (f.mapOs y).toAlgebra
  have : Module.Flat (X.Os (f y)) (Y.Os y) := Flat.stalkMap f y
  have : IsLocalHom (algebraMap (X.Os (f y)) (Y.Os y)) :=
    (inferInstance : IsLocalHom (f.mapOs y))
  have : Module.FaithfullyFlat (X.Os (f y)) (Y.Os y) := .of_flat_of_isLocalHom
  exact normal_descent _ (Y.Os y)

set_option backward.isDefEq.respectTransparency false in
lemma normal_Sp [IsDomain R] [IsIntegrallyClosed R] : Surface.IsNormal (Sp R) := by
  intro x
  let := ((Sp R).ptOs x).toRingHom.toAlgebra
  have := Sp.isLocalization_ptOs x
  have hm : x.asIdeal.primeCompl ≤ R⁰ := x.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hm,
    isIntegrallyClosed_of_isLocalization _ _ hm⟩

lemma normal_generalize {x y : X} (h : Surface.NormalAt X x) (hs : y ⤳ x) :
    Surface.NormalAt X y := by
  obtain ⟨z,rfl⟩ : y ∈ Set.range (X.fromSpecStalk x) := by rwa [Scheme.range_fromSpecStalk]
  exact normal_of_flat _ z (@normal_Sp (X.Os x) _ h.1 h.2 z)

lemma normal_closed [JacobsonSpace X] (h : ∀ x, IsClosed {x} → Surface.NormalAt X x) :
    Surface.IsNormal X := by
  intro x
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  exact normal_generalize (h y hc) (specializes_iff_mem_closure.mpr hy)

scoped instance jacobson_Int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · rw [h, ← le_bot_iff]
    intro x hx
    have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    change x = 0
    omega
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma prime_closed [LocallyOfFiniteType (toZ X)] (x : X.pt k) (hx : IsClosed {x.support}) :
    ∃ q : Nat.Primes, CharP k q := by
  obtain hp|hp := CharP.char_is_prime_or_zero k (ringChar k)
  · exact ⟨⟨_,hp⟩,inferInstanceAs (CharP k (ringChar k))⟩
  · have : CharP k 0 := hp ▸ (inferInstance : CharP k (ringChar k))
    have := CharP.charP_to_charZero k
    have hc : IsClosed {((toZ X).pt x).support} :=
      (toZ X).closePoints_subset_preimage_closedPoints hx
    have he := coheight_Sp_closed Int.not_isField _ hc
    rw [← idealHeight_eq_coheight, Sp.support_asIdeal_field,
      Subsingleton.elim ((toZ X).pt x).toRingHom (Int.castRingHom k),
      (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective,
      Ideal.height_bot] at he
    exact (zero_ne_one he).elim

lemma flat_Sp [IsDomain R] [CharZero R] : Flat (toZ (Sp R)) := by
  rw [Subsingleton.elim (toZ _) (Sp.map (algebraMap ℤ R))]
  exact Flat.SpecMap_iff.mpr
    (show (algebraMap ℤ R).Flat from RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ R))

open ModelSpec

variable {q : Nat.Primes}

lemma char_zero [IsDomain R] [IsDiscreteValuationRing R] {r : R →+* k}
    (h : Base q r) : CharZero R := by
  obtain hp | hp := CharP.char_is_prime_or_zero R (ringChar R)
  · have hu := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr h.uniformizer
    have hz := CharP.cast_eq_zero R (ringChar R)
    have he : (q:ℕ)=ringChar R := by
      by_contra hq
      exact hu.not_isUnit ((Lvl.isUnit_of_residue (q := ⟨_,hp⟩) (hz ▸ not_isUnit_zero)).mpr
        (fun hd => hq ((Nat.prime_dvd_prime_iff_eq hp q.prop).mp hd).symm))
    exact (hu.ne_zero (he.symm ▸ hz)).elim
  · have : CharP R 0 := hp ▸ (inferInstance : CharP R (ringChar R))
    exact CharP.charP_to_charZero R

namespace Chart.Interior

variable [EC.LiftTheory] {c : Chart} (D : c.Interior)

lemma normal_pt [IsAlgClosed k] [CharP k q] (x : D.scheme.pt k) :
    Surface.NormalAt D.scheme x.support := by
  have : Fact (q:ℕ).Prime := ⟨q.prop⟩
  let R := WittVector q k
  let r : R →+* k := WittVector.constantCoeff
  have b : Base q r :=
    ⟨(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible _),
      fun a => ⟨WittVector.mk q (fun _ => a), rfl⟩⟩
  have := char_zero b
  have : Flat (Fiber.fst D.scheme R) := MorphismProperty.of_isPullback
    (P := @Flat) (Fiber.isPullback D.scheme R).flip flat_Sp
  rw [← Fiber.fst_point x r, Scheme.pt.support_pt]
  have := D.regular_O b x
  exact normal_of_flat _ _ (normal_regular _)

lemma isNormal : Surface.IsNormal D.scheme := by
  have := LocallyOfFiniteType.jacobsonSpace (toZ D.scheme)
  apply normal_closed
  intro x hx
  let k := AlgebraicClosure (D.scheme.residueField x)
  let y : D.scheme.pt k := (D.scheme.ptRes x).map (algebraMap _ _)
  have hy : y.support = x := (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes ..)
  obtain ⟨q,hq⟩ := prime_closed y (by rwa [hy])
  rw [← hy]
  exact D.normal_pt (q := q) y

end Chart.Interior
end ModelProof
end OAI.NumberTheory.Transcendence.Modularity.LLC
