module

public import OAI.NumberTheory.Transcendence.MixedTate.BG.Aff
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Affine Brown–Gersten: locating a surviving class

Induct on the height bound for primes disjoint from a multiplicative
system M. To show a class dies after inverting M, it suffices to show
it dies at each such prime. We prove this by directly showing the elements
whose basic opens kill it form an ideal (in the localization).

The key MV lemma: if a class dies on D(a) and after pullback by a Nis
neighbourhood along V(a), it dies upon inverting M. Indeed any gluing
obstruction on the overlap dies near V(a): after passing to the limit of
neighbourhoods, the overlap has strictly smaller height. Apply this also
to Zariski squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.BG

open Function

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {a : R}

theorem Nis.away {b : R}
    (h : ∀ {T : Type} [CommRing T] (g : R →+* T), g a = 0 → IsUnit (g b)) :
    Nis a (toD b) where
  et := toD_et b
  lift g e := by
    obtain ⟨l, hl⟩ := viaD (h g e)
    exact ⟨l, hl, fun _ k => viaD_ext (k.trans hl.symm)⟩

/-- Shrink the base by `s`, and additionally the Nis neighbourhood by
an element invertible mod `a` after inverting `s`. -/
theorem Nis.shrink (n : Nis a f) (s w : R)
    (h : ∀ {T : Type} [CommRing T] (g : R →+* T), g a = 0 → IsUnit (g s) → IsUnit (g w)) :
    ∃ (B : Type) (_ : CommRing B) (j : S →+* B) (f' : Localization.Away s →+* B),
      j.comp f = f'.comp (toD s) ∧ Nis (toD s a) f' ∧ IsUnit (j (f w)) := by
  let j := toD (f (s*w))
  have u : IsUnit ((j.comp f) s) ∧ IsUnit (j (f w)) := by
    have z : IsUnit ((j.comp f) (s*w)) := toD_unit _
    rw [map_mul (j.comp f), IsUnit.mul_iff] at z
    exact z
  obtain ⟨f', e⟩ := viaD u.1
  refine ⟨_, inferInstance, j, f', e.symm, ⟨et_cancel (toD_et s)
    (by rw [e]; exact et_trans n.et (toD_et _)), ?_⟩, u.2⟩
  intro T _ g z
  obtain ⟨l, el, un⟩ := n.lift (g.comp (toD s)) z
  obtain ⟨k, ek⟩ := viaD (show IsUnit (l (f (s*w))) by
    have us := (toD_unit s).map g
    rw [← RingHom.comp_apply, el, map_mul]
    exact us.mul (h _ z us))
  exact ⟨k, viaD_ext (by rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc, ek, el]),
    fun m em => viaD_ext ((un _ (by
      change (m.comp j).comp f = g.comp (toD s)
      rw [RingHom.comp_assoc, ← e, ← RingHom.comp_assoc, em])).trans ek.symm)⟩

/-! ## Height bounds -/

open PrimeSpectrum
open Order (height)

theorem ht_et (h : f.Etale) (q : PrimeSpectrum S) :
    height q ≤ height (q.comap f) := by
  apply Order.height_le_height_apply_of_strictMono
  intro p q l
  apply lt_of_le_of_ne (Ideal.comap_mono l.le)
  algebraize [f]
  intro e
  exact l.ne (PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq
    (R := R) _ _ l.le e))

abbrev outside (p : PrimeSpectrum R) : Submonoid R := p.asIdeal.primeCompl

theorem out_rev (p q : PrimeSpectrum R) : outside p ≤ outside q ↔ q ≤ p :=
  ⟨fun h _ m => by_contra fun n => h n m, fun h _ n m => n (h m)⟩

theorem prime_disjoint (I : Ideal R) (M : Submonoid R) (h : ∀ x ∈ M, x ∉ I) :
    ∃ p : PrimeSpectrum R, M ≤ outside p ∧ I ≤ p.asIdeal := by
  obtain ⟨p, hp, ip, d⟩ := I.exists_le_prime_disjoint M
    (Set.disjoint_left.mpr (fun _ hm hx => h _ hx hm))
  exact ⟨⟨p, hp⟩, fun _ hm hx => Set.disjoint_left.mp d hx hm, ip⟩

theorem avoids_unit (p : PrimeSpectrum R) {x : R} (h : IsUnit x) : x ∉ p.asIdeal :=
  fun hm => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm h)

/-- Height below n at all primes avoiding a multiplicative system. -/
def Hlt (n : ℕ) (M : Submonoid R) : Prop :=
  ∀ p : PrimeSpectrum R, M ≤ outside p → height p < n

variable {n : ℕ} {M : Submonoid R}

theorem Hlt.map (l : Hlt n M) (h : f.Etale) : Hlt n (M.map f) :=
  fun q i => (ht_et h q).trans_lt (l _ (fun _ m => i (Submonoid.mem_map.mpr ⟨_, m, rfl⟩)))

theorem Hlt.mono {N : Submonoid R} (l : Hlt n M) (h : M ≤ N) : Hlt n N :=
  fun p i => l p (h.trans i)

theorem outside_hlt {p : PrimeSpectrum R} (h : height p < n) : Hlt n (outside p) :=
  fun q i => (Order.height_mono ((out_rev p q).mp i)).trans_lt h

theorem ht_lt {p q : PrimeSpectrum R} (l : p < q) (h : height q < (n+1 : ℕ)) :
    height p < n := by
  have lt : height p < ⊤ := lt_of_le_of_lt (Order.height_mono l.le) (h.trans_le le_top)
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (by simp)] at h
  exact (Order.height_strictMono l lt).trans_le h

/-- Elements congruent mod `a` to an element of `M`. -/
def jac (M : Submonoid R) (a : R) : Submonoid R where
  carrier := {w | ∃ s ∈ M, ∃ r, w + a*r = s}
  one_mem' := ⟨1, M.one_mem, 0, by ring⟩
  mul_mem' := by
    rintro x y ⟨_, mx, u, rfl⟩ ⟨_, my, v, rfl⟩
    exact ⟨_, M.mul_mem mx my, x*v + u*y + a*u*v, by ring⟩

theorem jac_ht (l : Hlt (n+1) M) {p : PrimeSpectrum R}
    (h : jac M a ≤ outside p) (ha : a ∉ p.asIdeal) :
    height p < n := by
  obtain ⟨q, i, pq⟩ := prime_disjoint (p.asIdeal ⊔ Ideal.span {a}) M (by
    intro s m mem
    obtain ⟨w, pw, b, ab, e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ab
    exact h (show w ∈ jac M a from ⟨s, m, r, e⟩) pw)
  apply ht_lt _ (l q i)
  obtain ⟨pq, aq⟩ := sup_le_iff.mp pq
  exact lt_of_le_of_ne pq (fun e => ha (e.symm ▸ aq (Ideal.mem_span_singleton_self a)))

theorem Hlt.overlap (l : Hlt (n+1) M) (h : f.Etale) (u : IsUnit (f a)) :
    Hlt n ((jac M a).map f) :=
  fun q i => (ht_et h q).trans_lt (jac_ht l
    (fun _ m => i (Submonoid.mem_map.mpr ⟨_, m, rfl⟩)) (avoids_unit q u))

theorem Hlt.punctured {p : PrimeSpectrum R} (l : height p < (n+1 : ℕ))
    (h : f.Etale) (m : a ∈ p.asIdeal) (u : IsUnit (f a)) :
    Hlt n ((outside p).map f) := by
  intro q i
  apply (ht_et h q).trans_lt (ht_lt _ l)
  exact lt_of_le_of_ne ((out_rev _ _).mp (fun _ m => i (Submonoid.mem_map.mpr ⟨_, m, rfl⟩)))
    (fun e => avoids_unit q u ((show a ∈ (q.comap f).asIdeal from e.symm ▸ m)))

end

open PrimeSpectrum CategoryTheory
open Order (height)

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k] {A B C D : Aff k}

/-! ## Obstruction API -/

variable {F : Theory k} [good : Fact (Good F)] {i : ℤ} {x : F.H i A}

/-- Death after a ring map (to an arbitrary ring). -/
def Dead (x : F.H i A) (f : A.R →+* R) : Prop :=
  ∀ (B : Aff k) (u : A ⟶ B) (g : R →+* B.R), g.comp f = u.hom → F.map u x = 0

omit good in
theorem Dead.post {f : A.R →+* R} (h : Dead x f) (g : R →+* S) : Dead x (g.comp f) :=
  fun _ u l e => h _ u (l.comp g) (by rw [RingHom.comp_assoc, e])

theorem dead_comp (u : A ⟶ B) (f : B.R →+* R) :
    Dead x (f.comp u.hom) ↔ Dead (F.map u x) f := by
  constructor
  · intro h C v g e
    rw [← good.out.comp]
    exact h _ _ g (by rw [← RingHom.comp_assoc, e]; rfl)
  · intro h C v g e
    let w : B ⟶ C := ⟨g.comp f, by
      rw [← u.over, RingHom.comp_assoc, ← RingHom.comp_assoc _ _ f,
        ← RingHom.comp_assoc, e, v.over]⟩
    have : u ≫ w = v := Aff.Hom.ext e
    rw [← this, good.out.comp]
    exact h _ w g rfl

theorem dead_id : Dead x (RingHom.id _) ↔ x = 0 :=
  ⟨fun h => by rw [← good.out.id x]; exact h _ (𝟙 A) (RingHom.id _) rfl,
    fun e _ _ _ _ => by rw [e, good.out.zero]⟩

theorem dead_hom (u : A ⟶ B) : Dead x u.hom ↔ F.map u x = 0 :=
  (dead_comp u (RingHom.id _)).trans dead_id

theorem dead_trivial [Subsingleton R] (f : A.R →+* R) : Dead x f := by
  intro B u g _
  have : Subsingleton B.R := by
    apply subsingleton_of_zero_eq_one
    rw [← map_zero g, ← map_one g, Subsingleton.elim (0 : R) 1]
  exact good.out.empty B _

/-- Death after inverting one element. -/
abbrev Dies (x : F.H i A) (a : A.R) : Prop := Dead x (toD a)

theorem dies_iff (a : A.R) : Dies x a ↔ F.map (A.res a) x = 0 :=
  dead_hom (A.res a)

omit good in
theorem Dies.via {a : A.R} (h : Dies x a) {f : A.R →+* R} (u : IsUnit (f a)) :
    Dead x f := by
  obtain ⟨g, rfl⟩ := viaD u
  exact h.post g

theorem Dies.map {a : A.R} (h : Dies x a) (u : A ⟶ B) :
    Dies (F.map u x) (u.hom a) :=
  (dead_comp _ _).mp (h.via (by exact toD_unit _))

omit good in
theorem Dies.mul_left {a : A.R} (h : Dies x a) (b) : Dies x (b * a) :=
  h.via (isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact toD_unit _))

theorem dies_zero (x : F.H i A) : Dies x 0 := by
  have : Subsingleton (Localization.Away (0 : A.R)) := by
    apply subsingleton_of_zero_eq_one
    have := toD_unit (0 : A.R)
    rw [map_zero, isUnit_zero_iff] at this
    exact this
  exact dead_trivial _

/-- Death after two steps of localization. -/
theorem dies_mul_iff (a b : A.R) :
    Dies x (a*b) ↔ Dies (F.map (A.res a) x) (toD a b) := by
  rw [Dies, Dies, ← dead_comp]
  constructor
  · intro h
    apply Dies.via h
    rw [map_mul]
    exact ((toD_unit a).map (toD (toD a b))).mul (toD_unit (toD a b))
  · intro h
    have u := toD_unit (a*b)
    rw [map_mul, IsUnit.mul_iff] at u
    obtain ⟨f, e⟩ := viaD u.1
    obtain ⟨g, t⟩ := viaD (show IsUnit (f (toD a b)) from
      by rw [← RingHom.comp_apply, e]; exact u.2)
    rw [← e, ← t]
    exact h.post g

/-- Death near a multiplicative system. -/
def Kills (M : Submonoid A.R) (x : F.H i A) : Prop := ∃ s ∈ M, Dies x s

def Below (F : Theory k) (n : ℕ) : Prop :=
  ∀ {A : Aff k} {i} {M : Submonoid A.R}, Hlt n M → ∀ x : F.H i A, Kills M x

theorem below_zero (F : Theory k) [Fact (Good F)] : Below F 0 := by
  intro A i M h x
  have : (0 : A.R) ∈ M := by
    by_contra ne
    obtain ⟨p, l, _⟩ := prime_disjoint (⊥ : Ideal A.R) M
      (fun a m z => ne ((show a = 0 from z) ▸ m))
    simpa using h p l
  exact ⟨0, this, dies_zero x⟩

omit good in
theorem kills_map_iff (M : Submonoid R) (f : R →+* A.R) :
    Kills (M.map f) x ↔ ∃ s ∈ M, Dies x (f s) :=
  ⟨by
    rintro ⟨_, ⟨s, m, rfl⟩, h⟩
    exact ⟨s, m, h⟩,
   fun ⟨s, m, h⟩ => ⟨_, ⟨s, m, rfl⟩, h⟩⟩

theorem kills_step (M : Submonoid A.R) (a : A.R) :
    Kills (M.map (A.res a).hom) (F.map (A.res a) x) ↔ ∃ s ∈ M, Dies x (a*s) := by
  rw [kills_map_iff]
  exact exists_congr fun s => and_congr_right fun _ => (dies_mul_iff _ _).symm

theorem kills_of_step {M : Submonoid A.R} {a : A.R} (m : a ∈ M)
    (h : Kills (M.map (A.res a).hom) (F.map (A.res a) x)) : Kills M x := by
  obtain ⟨s, hs, z⟩ := (kills_step _ _).mp h
  exact ⟨_, M.mul_mem m hs, z⟩

/-! ## Key gluing lemma -/

/-- Given a shrunk ring-level square, produce a morphism of patches. -/
private theorem Patch.restrict (p : Patch k) {C : Aff k} (u : p.A ⟶ C)
    (v : p.B.R →+* R) {f : C.R →+* R} (n : Nis (u.hom p.a) f)
    (e : v.comp p.f.hom = f.comp u.hom) :
    let q : Patch k := ⟨C, _, u.hom p.a, Aff.toEt f n.et, n⟩
    ∃ h : p.Hom q, h.A = u ∧ h.B.hom = v := by
  intro q
  let j : p.B ⟶ q.B := ⟨v, by
    rw [← p.f.over, ← RingHom.comp_assoc, e, RingHom.comp_assoc, u.over]; rfl⟩
  have sq : u ≫ q.f = p.f ≫ j := Aff.Hom.ext e.symm
  have un : IsUnit ((j ≫ q.j).hom p.b) := by
    have : j.hom p.b = q.b := RingHom.congr_fun e p.a
    change IsUnit (toD q.b (j.hom p.b))
    rw [this]; exact toD_unit _
  obtain ⟨r, hr⟩ := Aff.res_univ _ _ un
  have hl : u ≫ q.i = p.i ≫ u.loc p.a := (Aff.res_loc ..).symm
  refine ⟨⟨u, j, u.loc p.a, r, sq, hl, hr.symm, ?_⟩, rfl, rfl⟩
  rw [← cancel_epi p.i, p.sq_assoc, hr, ← Category.assoc, ← hl, Category.assoc,
    q.sq, ← Category.assoc, sq, Category.assoc]

variable {n : ℕ} {M : Submonoid A.R}

private theorem glue_patch (ih : Below F n)
    (p : Patch k) {M : Submonoid p.A.R} (l : Hlt (n+1) M) {x : F.H i p.A}
    (a : Dies x p.a) (b : Dead x p.f.hom) :
    Kills M x := by
  obtain ⟨m, y, lift⟩ := good.out.mv p x ((dies_iff _).mp a) ((dead_hom _).mp b)
  let c := (p.f ≫ p.j).hom
  have kill : Kills ((jac M p.a).map c) y :=
    ih (l.overlap (et_trans p.nis.et (toD_et _)) (toD_unit p.b)) y
  obtain ⟨w, ⟨s, ms, r, e⟩, d⟩ := (kills_map_iff _ c).mp kill
  obtain ⟨B, _, v, f, sq, nis, vw⟩ := p.nis.shrink s w (by
    intro T _ g z u
    rw [← e, map_add, map_mul, z, zero_mul, add_zero] at u; exact u)
  let u := p.A.res s
  let q : Patch k := ⟨_, _, u.hom p.a, Aff.toEt (A := p.A.loc s) f nis.et, nis⟩
  obtain ⟨h, hu, hv⟩ : ∃ h : p.Hom q, h.A = u ∧ h.B.hom = v :=
    p.restrict u v nis sq
  have z : IsUnit (h.V.hom (c w)) := by
    change IsUnit ((p.j ≫ h.V).hom (p.f.hom w))
    rw [← h.j, Aff.comp_hom, RingHom.comp_apply]
    exact (show IsUnit (h.B.hom _) from by rw [hv]; exact vw).map q.j.hom
  refine ⟨s, ms, (dies_iff _).mpr ?_⟩
  change F.map u x = 0
  rw [← hu]
  exact lift q h ((dead_hom _).mp (d.via z))

/-- Gluing in ring language. -/
theorem glue (ih : Below F n) (l : Hlt (n+1) M) {a : A.R}
    {f : A.R →+* R} (nis : Nis a f) (d : Dies x a) (e : Dead x f) :
    Kills M x :=
  glue_patch ih ⟨A, _, a, Aff.toEt f nis.et, nis⟩ l d e

/-! ## Locating a surviving prime -/

private theorem combine (ih : Below F n) (l : Hlt (n+1) M)
    (a b : A.R) (da : Dies x a) (db : Dies x b) :
    ∃ s ∈ M, Dies x ((a+b)*s) := by
  let r := A.res (a+b)
  apply (kills_step _ _).mp
  have u : IsUnit (r.hom a + r.hom b) := by rw [← map_add]; exact toD_unit _
  exact glue ih (l.map (show r.hom.Etale from toD_et _))
    (Nis.away (b := r.hom b) (fun g e => by
      have := u.map g
      rw [map_add, e, zero_add] at this
      exact this)) (da.map r) (db.map r)

private def killIdeal (ih : Below F n) (l : Hlt (n+1) M) (x : F.H i A) : Ideal A.R where
  carrier := {a | ∃ s ∈ M, Dies x (a*s)}
  zero_mem' := ⟨1, M.one_mem, by rw [mul_one]; exact dies_zero x⟩
  smul_mem' := by
    rintro r a ⟨s, m, d⟩
    exact ⟨s, m, by rw [smul_eq_mul, mul_assoc]; exact d.mul_left r⟩
  add_mem' := by
    rintro a b ⟨s, ms, da⟩ ⟨t, mt, db⟩
    obtain ⟨u, mu, d⟩ := combine ih l _ _ (da.mul_left t) (db.mul_left s)
    exact ⟨s*t*u, M.mul_mem (M.mul_mem ms mt) mu,
      (show (t*(a*s)+s*(b*t))*u = (a+b)*(s*t*u) by ring) ▸ d⟩

theorem locate (ih : Below F n) (l : Hlt (n+1) M) (h : ¬ Kills M x) :
    ∃ p : PrimeSpectrum A.R, M ≤ outside p ∧ ¬ Kills (outside p) x := by
  obtain ⟨p, mp, le⟩ := prime_disjoint (killIdeal ih l x) M (by
    rintro _ m ⟨_, s, d⟩; exact h ⟨_, M.mul_mem m s, d⟩)
  exact ⟨p, mp, fun ⟨_, m, d⟩ => m (le ⟨1, M.one_mem, by rwa [mul_one]⟩)⟩

/-- Death at an étale neighbourhood which is an isomorphism along a
principal closed set through p suffices. -/
theorem kill_nis (ih : Below F n) {p : PrimeSpectrum A.R}
    (l : height p < (n+1 : ℕ)) {a : A.R} (m : a ∈ p.asIdeal)
    {f : A.R →+* R} (nis : Nis a f) (d : Dead x f) :
    Kills (outside p) x := by
  obtain ⟨s, ms, h⟩ := (kills_step _ _).mp
    (ih (Hlt.punctured l (show (A.res a).hom.Etale from toD_et _) m (toD_unit _))
      (F.map (A.res a) x))
  rw [mul_comm a, dies_mul_iff] at h
  obtain ⟨B, _, j, g, sq, nis', _⟩ := nis.shrink s s (fun _ _ u => u)
  apply kills_of_step ms
  apply glue ih ((outside_hlt l).map (show (A.res s).hom.Etale from toD_et _)) nis' h
  apply (dead_comp _ _).mp
  rw [Aff.res_hom, ← sq]
  exact d.post _

/-! ## Iterated covering strategy -/

/-- Galois cover (unbundled). -/
def IsGal (f : R →+* S) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : I → S →+* S), Gal f σ

/-- Remains dominated by a Galois cover after shrinking. -/
def Robust (f : R →+* S) : Prop :=
  ∀ {T : Type} [CommRing T] [Nontrivial T] (u : R →+* T),
    ∃ (D : Type) (_ : CommRing D) (v : T →+* D) (j : S →+* D),
      IsGal v ∧ v.comp u = j.comp f

/-- A strategy for reaching an affine target near a given point.
Allowed moves:

* shrink by an element outside the point;
* take a (robust) Galois covering and work at any of the lifts;
* as a final step, take a Nis neighbourhood which is an iso along a
  principal closed through the point.

Indexed also by an accumulated base ring map, purely for bookkeeping.
-/
inductive Reaches (f : R →+* S) :
    ∀ {T : Type} [CommRing T], (R →+* T) → PrimeSpectrum T → Prop
  | final {T D : Type} [CommRing T] [CommRing D] {u : R →+* T} {p : PrimeSpectrum T}
      (a : T) (m : a ∈ p.asIdeal) (j : T →+* D) (nis : Nis a j)
      (v : S →+* D) (e : v.comp f = j.comp u) : Reaches f u p
  | step {T U : Type} [CommRing T] [CommRing U]
      {u : R →+* T} {p : PrimeSpectrum T}
      (j : T →+* U) (et : j.Etale)
      (cover : Robust j ∨ ∃ t ∉ p.asIdeal, ∃ l, RingHom.comp l j = toD t)
      (next : ∀ q : PrimeSpectrum U, q.comap j = p → Reaches f (j.comp u) q) :
      Reaches f u p

theorem Reaches.shrink {T : Type} [CommRing T] {u : R →+* T}
    {f : R →+* S} {p : PrimeSpectrum T} (t : T) (m : t ∉ p.asIdeal)
    (h : ∀ q : PrimeSpectrum (Localization.Away t), q.comap (toD t) = p →
      Reaches f ((toD t).comp u) q) : Reaches f u p :=
  .step _ (toD_et _) (.inr ⟨t, m, _, RingHom.id_comp _⟩) h

theorem IsGal.kill {f : A.R →+* R} (g : IsGal f) (d : Dead x f) : x = 0 := by
  obtain ⟨I, fin, ne, σ, g⟩ := g
  let τ (j : I) : A.extEt f g.et ⟶ A.extEt f g.et :=
    ⟨σ j, by
      change (σ j).comp (f.comp _) = f.comp _
      rw [← RingHom.comp_assoc, g.base]⟩
  let p : GalCover k := ⟨A, _, I, Aff.toEt f g.et, τ, g⟩
  exact good.out.gal p x ((dead_hom p.f).mp d)

private theorem descend_gal {p : PrimeSpectrum A.R} (u : A ⟶ B)
    (h : Robust u.hom ∨ ∃ t ∉ p.asIdeal, ∃ l, RingHom.comp l u.hom = toD t)
    (d : Kills ((outside p).map u.hom) (F.map u x)) :
    Kills (outside p) x := by
  obtain ⟨s, m, s0⟩ := (kills_map_iff _ u.hom).mp d
  rcases h with r | ⟨t, mt, j, e⟩
  · refine ⟨s, m, ?_⟩
    cases subsingleton_or_nontrivial (Localization.Away s)
    · exact dead_trivial _
    obtain ⟨D, _, v, j, g, e⟩ := r (toD s)
    apply (dies_iff _).mpr
    apply g.kill
    rw [← dead_comp, Aff.res_hom, e, dead_comp]
    apply s0.via
    rw [← RingHom.comp_apply, ← e]
    exact (toD_unit s).map v
  · refine ⟨t*s, (outside p).mul_mem mt m, ?_⟩
    have z := toD_unit (t*s)
    rw [map_mul, IsUnit.mul_iff] at z
    obtain ⟨l, el⟩ := viaD z.1
    have w : (l.comp j).comp u.hom = toD (t*s) := by
      rw [RingHom.comp_assoc, e, el]
    rw [Dies, ← w, dead_comp]
    apply s0.via
    rw [← RingHom.comp_apply, w]
    exact z.2

private theorem kill_up {p : PrimeSpectrum A.R} (ih : Below F n)
    (l : height p < (n+1 : ℕ)) (u : A ⟶ B) (et : u.hom.Etale)
    (h : Robust u.hom ∨ ∃ t ∉ p.asIdeal, ∃ j, RingHom.comp j u.hom = toD t)
    (next : ∀ q : PrimeSpectrum B.R, q.comap u.hom = p →
      height q < (n+1 : ℕ) → Kills (outside q) (F.map u x)) :
    Kills (outside p) x := by
  apply descend_gal u h
  by_contra d
  obtain ⟨q, mq, r⟩ := locate ih ((outside_hlt l).map et) d
  have le : q.comap u.hom ≤ p :=
    (out_rev p _).mp (fun _ m => mq (Submonoid.mem_map.mpr ⟨_, m, rfl⟩))
  rcases lt_or_eq_of_le le with lt | eq
  · exact r (ih (outside_hlt ((ht_et et q).trans_lt (ht_lt lt l))) _)
  · exact r (next q eq ((ht_et et q).trans_lt (eq.symm ▸ l)))

def DiesAt (x : F.H i A) (u : A.R →+* R) (p : PrimeSpectrum R) : Prop :=
  ∃ s ∈ outside p, Dead x ((toD s).comp u)

theorem diesAt_iff (u : A ⟶ B) (p : PrimeSpectrum B.R) :
    DiesAt x u.hom p ↔ Kills (outside p) (F.map u x) :=
  exists_congr (fun _ => and_congr_right fun _ => dead_comp _ _)

theorem Reaches.kill (ih : Below F n) {f : A.R →+* R} (d : Dead x f)
    {u : A.R →+* S} {p : PrimeSpectrum S}
    (r : Reaches f u p) (l : height p < (n+1 : ℕ)) (et : u.Etale) :
    DiesAt x u p := by
  induction r with
  | final a m j nis v e =>
    apply (diesAt_iff (Aff.toEt (A := A) _ et) _).mpr
    apply kill_nis ih l m nis
    apply (dead_comp _ _).mp
    exact e ▸ d.post v
  | @step T U _ _ u p j je cover _ ind =>
    let g := Aff.toEt (A := A) _ et
    let h := Aff.toEt (A := A.extEt u et) _ je
    apply (diesAt_iff g _).mpr
    apply kill_up ih l h je cover
    intro q e b
    rw [← good.out.comp]
    exact (diesAt_iff (g ≫ h) _).mp (ind q e b (et_trans et je))

/-- Ring-theoretic input, proved separately. -/
def Refinement : Prop :=
  ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
    f.Etale → ∀ q : PrimeSpectrum S, Reaches f (RingHom.id R) (q.comap f)

theorem all_below (r : Refinement) (n : ℕ) : Below F n := by
  induction n with
  | zero => exact below_zero F
  | succ n ih =>
    intro A i M l x
    by_contra ne
    obtain ⟨p, m, h⟩ := locate ih l ne
    obtain ⟨B, f, q, et, d, rfl⟩ := good.out.vanish _ x p
    have := (diesAt_iff (𝟙 A) _).mp ((r f.hom et q).kill ih
      ((dead_hom f).mpr d) (l _ m) (et_id _))
    rw [good.out.id] at this
    exact h this

private theorem finite_height (A : Aff k) : ∃ n : ℕ, Hlt n (⊥ : Submonoid A.R) := by
  have := A.sm
  algebraize [A.base]
  obtain ⟨ι, _, f, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType k A.R)
  have b := ringKrullDim_le_of_surjective f.toRingHom s
  have dim : ringKrullDim k = 0 := Order.krullDim_eq_zero_of_unique
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, dim, zero_add] at b
  refine ⟨Nat.card ι + 1, fun p _ => ?_⟩
  rw [ENat.card_eq_coe_natCard] at b
  have le : height p ≤ Nat.card ι := by
    exact_mod_cast (Order.height_le_krullDim p).trans b
  exact le.trans_lt (by exact_mod_cast Nat.lt_succ_self _)

theorem of_refinement (r : Refinement) : Vanishing where
  kill F g _ A x := by
    let := Fact.mk g
    obtain ⟨_, h⟩ := finite_height A
    obtain ⟨s, m, d⟩ := all_below r _ h x
    have : s = 1 := m
    subst s
    exact dead_id.mp (d.via (by simp))

end OAI.NumberTheory.Transcendence.MixedTate.BG
