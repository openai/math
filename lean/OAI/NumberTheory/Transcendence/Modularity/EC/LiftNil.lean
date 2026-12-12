module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Multiplication
import OAI.NumberTheory.Transcendence.Geo.Proj.Jouanolou

/-!
# Lift homomorphisms through isogenies and along nilpotent thickenings

For affine test points, lift over nilpotent ideals using the Jouanolou
device to get a smooth affine factor. If I^(s+1) = 0 and n ∈ I then
multiplying by n^s eliminates the ambiguity in such lifts. Thus a hom
on the reduction times n^s lifts canonically. In the n invertible case,
reduction detects divisibility since it detects vanishing of n-torsion
points and [n] is universally the quotient by its kernel.

Application to deformation over a square-zero ideal containing n ≠ 0
(`iso_of_torsion`, local ring): suppose n-torsion of E can be matched
in F over the identification of reductions. Then the lift of n times
the identification kills n-torsion, so is divisible by n. Hence the
identification itself lifts.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {E F G : EC R}

/-- Kernel inclusion implies factorization, by faithfully flat descent. -/
theorem Hom.factor [IsLocalRing R] {f : E.Hom F} (hf : f ≠ 0) (g : E.Hom G)
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] (i : R →+* S) (P),
      f.act i P = 0 → g.act i P = 0) :
    ∃ l : F.Hom G, l.comp f = g := by
  obtain ⟨_, _⟩ := finite_flat hf
  have := surjective hf
  obtain ⟨l, hl⟩ : ∃ l, f.mor.hom ≫ l = g.mor.hom := by
    refine ⟨_, EffectiveEpi.fac _ _ ?_⟩
    intro Z a b hab
    apply Scheme.Hom.ext_local_pt
    intro S _ _ z
    obtain ⟨i, P, hP⟩ := E.exists_lift (a.pt z)
    obtain ⟨Q, hQ⟩ := E.lift_surj i (b.pt z) (by
      rw [← f.mor.over, ← Scheme.pt.pt_comp, ← Category.assoc, ← hab,
        Category.assoc, f.mor.over, Scheme.pt.pt_comp, ← hP]
      simp)
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, ← hP, ← hQ, ← lift_act, ← lift_act]
    congr 1
    rw [← sub_eq_zero, ← _root_.map_sub]
    apply h
    rw [_root_.map_sub, sub_eq_zero]
    apply F.lift_injective
    rw [lift_act, lift_act, hP, hQ, ← Scheme.pt.pt_comp, hab, Scheme.pt.pt_comp]
  let k : F.scheme ⟶ G.scheme :=
    ⟨l, by rw [← cancel_epi f.mor.hom, ← Category.assoc, hl, g.mor.over, f.mor.over]⟩
  have hk : f.mor ≫ k = g.mor := SFT.Hom.ext hl
  refine ⟨ofPointed k ?_, mor_injective hk⟩
  rw [← show mapOn f.mor (RingHom.id R) 0 = 0 from _root_.map_zero (f.act _),
    ← mapOn_comp, hk]
  exact _root_.map_zero (g.act _)

namespace LiftProof

section affine

open LineBundle
private theorem split_line {L : (Sp S).Line} {ι : Type} [Fintype ι]
    {s : ι → (Sp S).Raw} (h : L.Generates s) :
    ∃ t : ι → (Sp S).Raw, (∀ i, (L⁻¹).Reg (t i)) ∧ (∑ i, s i * t i) = 1 := by
  classical
  let I : Ideal S :=
    { carrier := {x | ∃ t : ι → (Sp S).Raw, (∀ i, (L⁻¹).Reg (t i)) ∧ (∑ i, s i * t i) = Sp.raw x}
      zero_mem' := ⟨fun _ => 0, fun _ => reg_zero _, by simp⟩
      add_mem' := by
        rintro a b ⟨t, ht, et⟩ ⟨u, hu, eu⟩
        exact ⟨fun i => t i + u i, fun i => (ht i).add (hu i),
          by rw [map_add, ← et, ← eu]; simp_rw [mul_add, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro a b ⟨t, ht, et⟩
        exact ⟨fun i => Sp.raw a * t i, fun i x => (ht i x).left_mul' (Sp.regAt_raw a x), by
          rw [smul_eq_mul, map_mul, ← et, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm ..⟩ }
  suffices I = ⊤ by
    obtain ⟨t, ht, et⟩ := (Ideal.eq_top_iff_one I).mp this
    exact ⟨t, ht, et.trans (map_one _)⟩
  by_contra hn
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal I hn
  let x : Sp S := ⟨m, inferInstance⟩
  obtain ⟨_, hg⟩ := (isAmple_one.eventually_globallyGenerated_mul (L⁻¹)).exists
  rw [one_pow, one_mul] at hg
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  obtain ⟨t, ht, hu⟩ := hg x
  have reg := (h.reg i).mul ht
  rw [mul_inv_cancel] at reg
  obtain ⟨a, ha⟩ := Sp.exists_raw _ (reg.regOn _).scheme
  refine (Sp.raw_unit_iff x a).mp (ha ▸ hi.mul hu) (le ?_)
  exact ⟨fun j => if j=i then t else 0, fun j => by dsimp; split; exact ht; exact reg_zero _,
    by simp [ha]⟩

private theorem affine_through_point {X : Scheme.{0}} {L : X.Line} (h : L.IsAmple)
    (q : Sp S ⟶ X) :
    ∃ (A : Type) (_ : CommRing A) (p : Sp A ⟶ X) (j : A →+* S),
      Smooth p ∧ Sp.map j ≫ p = q := by
  obtain ⟨_, _, σ, _, s, hs, ha⟩ := h.exists_generates
  let := Fintype.ofFinite σ
  obtain ⟨Y, p, _, hp⟩ := exists_splitsUniversal hs.reg
  have := hp.isAffine hs.reg ha
  have : Smooth p := by
    let : IsZariskiLocalAtTarget (@Smooth.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{0}) (Q := RingHom.Smooth)
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) _ hs.iSup_unitOpen fun i => ?_
    obtain ⟨_, e⟩ := hp.restrict hs.reg i
    rw [← e]
    infer_instance
  obtain ⟨t, ht, et⟩ := split_line (hs.pull q)
  obtain ⟨a, ea, -⟩ := hp.lift q t ⟨ht, et⟩
  obtain ⟨j, hj⟩ := Spec.map_surjective (a ≫ Y.isoSpec.hom)
  exact ⟨_, _, Y.isoSpec.inv ≫ p, j.hom, inferInstance,
    show Spec.map j ≫ _ = _ by rw [hj, Category.assoc, CategoryTheory.Iso.hom_inv_id_assoc, ea]⟩

lemma pt_surjective (i : R →+* S) (hi : Function.Surjective i)
    (hk : IsNilpotent (RingHom.ker i)) (E : EC R) (P : (E.map i).Pt) :
    ∃ Q : E.Pt, Q.map i = P := by
  have := IsProjective.isQuasiProjective E.scheme.π
  obtain ⟨_, h⟩ := IsQuasiProjective.exists_isAmple E.scheme.π
  obtain ⟨A, _, p, j, _, hj⟩ := affine_through_point h (E.lift i P).hom
  obtain ⟨a, ha⟩ : ∃ a, Sp.map a = p ≫ E.scheme.π := ⟨_, Sp.map_pre _⟩
  have hs : a.Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Sp.map a) by rw [ha]; infer_instance)
  obtain ⟨b, ib, ba⟩ := hs.formallySmooth.lift hi hk (a := j) (r := RingHom.id _) (by
    apply Function.LeftInverse.injective Sp.pre_map
    symm
    rw [Sp.map_comp, ha, ← Category.assoc, hj]
    exact congrArg Scheme.pt.hom (π_lift ..))
  obtain ⟨Q, hQ⟩ := E.lift_surj (RingHom.id _) ⟨Sp.map b ≫ p⟩
    (Scheme.pt.ext (show (_ ≫ _) ≫ _ = _ by
      rw [Category.assoc, ← ha, ← Sp.map_comp, ba]; rfl))
  refine ⟨Q, E.lift_injective i ?_⟩
  refine (E.map_lift (RingHom.id _) _ _).symm.trans ?_
  rw [hQ]
  exact Scheme.pt.ext (by simpa [← ib, Sp.map_comp] using! hj)

end affine

open Function

private lemma through_layers {I : Ideal R} {P : E.Pt} (hP : P.map (Ideal.Quotient.mk I) = 0)
    (n s : ℕ) (hs : I ^ (s + 1) = ⊥) :
    ((n : R) ∈ I → n ^ s • P = 0) ∧
      (IsUnit (n : R) → n • P = 0 → P = 0) := by
  induction s generalizing R with
  | zero =>
    have inj : Injective (Ideal.Quotient.mk I) := (RingHom.injective_iff_ker_eq_bot _).mpr
      (by simpa using hs)
    obtain rfl : P = 0 := Pt.map_injective inj (hP.trans (Pt.map_zero _).symm)
    simp
  | succ s ih =>
    let J := I ^ (s+1)
    let q := Ideal.Quotient.mk J
    let L := I.map q
    let r := Ideal.Quotient.mk L
    have red : (P.map q).map r = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, k.comp (Ideal.Quotient.mk I) = r.comp q :=
        ⟨Ideal.Quotient.lift I (r.comp q)
          (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q h)), RingHom.ext fun _ => rfl⟩
      refine (P.map_map ..).trans (show P.map (r.comp q) = 0 by
        rw [← hk, ← Pt.map_map, hP, Pt.map_zero]; rfl)
    obtain ⟨a, b⟩ := ih red (by simp [L, q, J, ← Ideal.map_pow])
    have hmul : I * J = ⊥ := (pow_succ' I _).symm.trans hs
    have hz : RingHom.ker q ^ 2 = ⊥ := by
      rw [sq, show RingHom.ker q = J from Ideal.mk_ker]
      exact bot_unique ((Ideal.mul_mono (Ideal.pow_le_self (by simp)) le_rfl).trans hmul.le)
    constructor
    · intro hn
      obtain ⟨x, _, hx, hq⟩ := (n ^ s • P).exists_infinitesimal q
        Ideal.Quotient.mk_surjective hz (by
          rw [Pt.map_nsmul]
          exact a (by simpa using Ideal.mem_map_of_mem q hn))
      rw [pow_succ', mul_smul, hx, nsmul_infinitesimal, infinitesimal_eq_zero]
      exact (hmul ▸ Ideal.mul_mem_mul hn (Ideal.Quotient.eq_zero_iff_mem.mp hq) :
        (n:R) * x ∈ (⊥ : Ideal R))
    · intro hn h
      obtain ⟨x, _, hx, -⟩ := P.exists_infinitesimal q Ideal.Quotient.mk_surjective hz
        (b (by simpa using hn.map q) (by rw [← Pt.map_nsmul, h, Pt.map_zero]))
      rw [hx, nsmul_infinitesimal, infinitesimal_eq_zero] at h
      rw [hx, infinitesimal_eq_zero]
      exact hn.mul_left_cancel (h.trans (mul_zero _).symm)

section deformation

variable {i : R →+* S} {j : R →+* T} (hi : Function.Surjective i)

private abbrev q (i : R →+* S) (j : R →+* T) := Ideal.Quotient.mk ((RingHom.ker i).map j)

include hi in
private lemma pushout (j : R →+* T) :
    ∃ k, (q i j).comp j = RingHom.comp k i := by
  exact ⟨i.liftOfSurjective hi ⟨(q i j).comp j, fun _ h => RingHom.mem_ker.mpr
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j h))⟩,
    by rw [RingHom.liftOfSurjective_comp]⟩

private def Fits (φ : (E.map i).Hom (F.map i)) (j : R →+* T)
    (P : (E.map j).Pt) (Q : (F.map j).Pt) : Prop :=
  ∀ {U : Type} [CommRing U] (p : T →+* U) (k : S →+* U) (e : p.comp j = k.comp i),
    φ.act k (P.mapTo p (congrArg E.map e)) = Q.mapTo p (congrArg F.map e)

variable {φ : (E.map i).Hom (F.map i)} {P : (E.map j).Pt} {Q : (F.map j).Pt}

private lemma Fits.map (h : Fits φ j P Q) {U : Type} [CommRing U] (l : T →+* U) :
    Fits φ (l.comp j) (P.map l) (Q.map l) := by
  intro V _ p k e
  have hP : (P.map l).mapTo p (congrArg E.map e) =
      P.mapTo (p.comp l) (congrArg E.map e) :=
    Pt.ext (Scheme.pt.map_map P.val l p)
  have hQ : (Q.map l).mapTo p (congrArg F.map e) =
      Q.mapTo (p.comp l) (congrArg F.map e) :=
    Pt.ext (Scheme.pt.map_map Q.val l p)
  erw [hP, hQ]
  exact h (p.comp l) k e

include hi

private lemma fits_of_q {k} (e : (q i j).comp j = RingHom.comp k i)
    (h : φ.act k (P.mapTo (q i j) (congrArg E.map e)) = Q.mapTo (q i j) (congrArg F.map e)) :
    Fits φ j P Q := by
  intro U _ p l el
  obtain ⟨a, rfl⟩ : ∃ a, RingHom.comp a (q i j) = p :=
    ⟨Ideal.Quotient.lift _ p (show _ ≤ RingHom.ker p from Ideal.map_le_iff_le_comap.mpr
      (fun x hx => RingHom.mem_ker.mpr (by
        rw [← RingHom.comp_apply, el, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]))),
      RingHom.ext fun _ => rfl⟩
  obtain rfl : l = a.comp k := by
    ext x
    obtain ⟨y, rfl⟩ := hi x
    rw [← RingHom.comp_apply, ← el, RingHom.comp_assoc, e]
    rfl
  have hP : P.mapTo (a.comp (q i j)) (congrArg E.map el) =
      (P.mapTo (q i j) (congrArg E.map e)).map a :=
    Pt.ext (Scheme.pt.map_map P.val (q i j) a).symm
  have hQ : Q.mapTo (a.comp (q i j)) (congrArg F.map el) =
      (Q.mapTo (q i j) (congrArg F.map e)).map a :=
    Pt.ext (Scheme.pt.map_map Q.val (q i j) a).symm
  erw [hP, hQ]
  exact (φ.act_map k _ a).trans (congrArg (fun X => Pt.map X a) h)

variable {n s : ℕ} (hn : (n : S) = 0) (hs : RingHom.ker i ^ (s + 1) = ⊥)

include hs in
private lemma exists_fit : ∃ Q, Fits φ j P Q := by
  obtain ⟨k, e⟩ := pushout hi j
  let Q' : ((F.map i).map k).Pt := φ.act k (P.mapTo (q i j) (congrArg E.map e))
  obtain ⟨Q, hQ⟩ := pt_surjective (q i j) Ideal.Quotient.mk_surjective
    ⟨s+1, by rw [show q i j = Ideal.Quotient.mk _ from rfl,
      Ideal.mk_ker, ← Ideal.map_pow, hs, Ideal.map_bot]; rfl⟩ (F.map j)
    (Q'.cast (congrArg F.map e.symm))
  exact ⟨Q, fits_of_q hi e (Pt.ext (congrArg Pt.val hQ).symm)⟩

include hn hs

private lemma Fits.unique (h : Fits φ j P Q) {Q'} (h' : Fits φ j P Q') :
    n ^ s • Q = n ^ s • Q' := by
  obtain ⟨k, e⟩ := pushout hi j
  have red : (Q - Q').map (q i j) = 0 := by
    rw [Pt.map_sub, sub_eq_zero]
    have eq := congrArg Pt.val ((h _ _ e).symm.trans (h' _ _ e))
    exact Pt.ext eq
  rw [← sub_eq_zero, ← smul_sub]
  apply (through_layers red n s (by rw [← Ideal.map_pow, hs, Ideal.map_bot])).1
  simpa using Ideal.mem_map_of_mem j
    (show (n:R) ∈ RingHom.ker i by simpa [RingHom.mem_ker] using hn)

set_option maxHeartbeats 700000 in
private lemma lift_aux (φ : (E.map i).Hom (F.map i)) :
    ∃ f : E.Hom F, f.map i = n ^ s • φ ∧
      ∀ {T : Type} [CommRing T] (j : R →+* T) {P Q},
        Fits φ j P Q → f.act j P = n ^ s • Q := by
  have ex {T : Type} [CommRing T] (j : R →+* T) (P) : ∃ Q, Fits φ j P Q := exists_fit hi hs
  choose ql h using @ex
  let point {T : Type} [CommRing T] (j : R →+* T) (P : (E.map j).Pt) : (F.map j).Pt :=
    n ^ s • ql j P
  have hadd {T : Type} [CommRing T] (j : R →+* T) (P Q : (E.map j).Pt) :
      point j (P + Q) = point j P + point j Q := by
    change n ^ s • ql j (P + Q) = n ^ s • ql j P + n ^ s • ql j Q
    rw [← smul_add]
    apply Fits.unique hi hn hs (h j (P + Q))
    intro U _ p k e
    erw [Pt.mapTo_add, map_add, Pt.mapTo_add, h j P p k e, h j Q p k e]
    rfl
  have hmap {T U : Type} [CommRing T] [CommRing U] (j : R →+* T)
      (P : (E.map j).Pt) (l : T →+* U) :
      point (l.comp j) (P.map l) = (point j P).map l := by
    change n ^ s • ql (l.comp j) (P.map l) = (n ^ s • ql j P).map l
    rw [Pt.map_nsmul]
    exact Fits.unique hi hn hs (h (l.comp j) (P.map l)) (Fits.map (h j P) l)
  obtain ⟨f, hf⟩ := Hom.exists_of_nat point @hadd @hmap
  refine ⟨f, Hom.ext ?_, fun j P Q fit =>
    (hf j P).trans (Fits.unique hi hn hs (h j P) fit)⟩
  intro T _ k P
  have hk := h (k.comp i) P (RingHom.id _) k rfl
  erw [Pt.mapTo_refl, Pt.map_id, Pt.mapTo_refl, Pt.map_id] at hk
  exact (Hom.map_act f i k P).trans ((hf (k.comp i) P).trans
    ((congrArg (n ^ s • ·) hk.symm).trans (Hom.nsmul_act φ k (n ^ s) P).symm))

end deformation

lemma lift_nil (i : R →+* S) (hi : Function.Surjective i)
    (n s : ℕ) (hn : (n : S) = 0)
    (hs : RingHom.ker i ^ (s + 1) = ⊥)
    (E F : EC R) (φ : (E.map i).Hom (F.map i)) :
    ∃ f : E.Hom F, f.map i = n ^ s • φ := by
  obtain ⟨f, h, -⟩ := lift_aux hi hn hs φ
  exact ⟨f, h⟩

variable [IsLocalRing R]

open PrimeSpectrum in
private lemma isLocal_nil {i : R →+* S} (hi : Function.Surjective i)
    (hk : IsNilpotent (RingHom.ker i)) : IsLocalRing S := by
  obtain ⟨n, h⟩ := hk
  have hs : Function.Surjective (comap i) := by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hi,
      ← zeroLocus_pow _ (Nat.succ_ne_zero n), pow_succ, h]
    simp
  obtain ⟨x, -⟩ := hs (IsLocalRing.closedPoint R)
  have : Nontrivial S := ⟨0, 1, fun e => (Ideal.IsPrime.one_notMem x.isPrime)
    (e ▸ x.asIdeal.zero_mem)⟩
  have := IsLocalHom.of_comap_surjective i hs
  exact IsLocalRing.of_surjective i hi

private lemma divide {n : ℕ} (hn : n ≠ 0) {f : E.Hom F}
    (h : ∀ {T : Type} [CommRing T] (j : R →+* T) (P), n • P = 0 → f.act j P = 0) :
    ∃ g : E.Hom F, n • g = f := by
  simpa using Hom.factor (show (n : E.End) ≠ 0 by exact_mod_cast hn) f
    (fun j P e => h j P (by simpa using e))

lemma divisible_nil (i : R →+* S) (hi : Function.Surjective i)
    (hk : IsNilpotent (RingHom.ker i))
    {E F : EC R} (f : E.Hom F) {n : ℕ} (hu : IsUnit (n : R))
    (φ : (E.map i).Hom (F.map i)) (h : f.map i = n • φ) :
    ∃ g : E.Hom F, g.map i = φ ∧ n • g = f := by
  have := isLocal_nil hi hk
  have hn : n ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨g, hg⟩ := divide hn (f := f) (by
    intro T _ j P e
    obtain ⟨s, hs⟩ := hk
    apply (through_layers (I := (RingHom.ker i).map j) _ n s (by
      rw [← Ideal.map_pow, pow_succ, hs, zero_mul]; exact Ideal.map_bot)).2
      (by simpa using hu.map j) (by rw [← map_nsmul, e, map_zero])
    obtain ⟨k, ek⟩ := pushout hi j
    have red (Q : (E.map (k.comp i)).Pt) (he : n • Q = 0) :
        f.act (k.comp i) Q = 0 := by
      erw [← f.map_act i k, h, Hom.nsmul_act, ← map_nsmul, he, map_zero]
      rfl
    rw [← ek] at red
    rw [← Hom.act_map]
    exact red _ (by erw [← Pt.map_nsmul, e, Pt.map_zero]; rfl))
  exact ⟨g, nsmul_right_injective hn (by beta_reduce; rw [← h, ← hg, Hom.map_nsmul]), hg⟩

private lemma identity_iso {A B : EC S} (e : B = A) :
    ∃ τ : A.Iso B, τ.c = 1 ∧ ∀ {T : Type} [CommRing T] (k : S →+* T) (P),
      (τ.hom.act k P).val = P.val := by
  subst B
  exact ⟨Iso.refl A, rfl, by simp⟩

lemma iso_of_torsion (i : R →+* S) (hi : Function.Surjective i) (hk : RingHom.ker i ^ 2 = ⊥)
    {n : ℕ} (hn : (n : S) = 0) (hn' : n ≠ 0)
    (E F : EC R) (he : F.map i = E.map i)
    (lift_torsion : ∀ {T : Type} [CommRing T] (j : R →+* T)
      (P : (E.map j).Pt), n • P = 0 →
        ∃ Q : (F.map j).Pt, n • Q = 0 ∧
          (Q.map (Ideal.Quotient.mk ((RingHom.ker i).map j))).val =
          (P.map (Ideal.Quotient.mk ((RingHom.ker i).map j))).val) :
    ∃ σ : E.Iso F, σ.mapTo i rfl he = Iso.refl _ := by
  have := isLocal_nil hi ⟨2, hk⟩
  obtain ⟨τ, τc, τact⟩ := identity_iso he
  obtain ⟨f, hf, h⟩ := lift_aux hi hn (s := 1) hk τ.hom
  rw [pow_one] at hf h
  obtain ⟨g, hg⟩ := divide hn' (f := f) (by
    intro T _ j P hP
    obtain ⟨Q, hQ, v⟩ := lift_torsion j P hP
    obtain ⟨k, ek⟩ := pushout hi j
    have fit : Fits τ.hom j P Q :=
      fits_of_q hi ek (Pt.ext ((τact _ _).trans v.symm))
    exact (h j fit).trans hQ)
  have eq : g.map i = τ.hom := nsmul_right_injective hn'
    ((Hom.map_nsmul ..).symm.trans (hg.symm ▸ hf))
  obtain ⟨σ, rfl⟩ := Hom.of_degree_one (show g.degree = 1 by
    rw [← g.degree_map i, eq, τ.degree])
  have eq' : σ.map i = τ := Iso.hom_injective (by simpa)
  exact ⟨σ, Iso.ext ((congrArg Iso.c eq').trans τc)⟩

end LiftProof
end OAI.NumberTheory.Transcendence.Modularity.EC
