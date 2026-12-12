module

public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import all OAI.NumberTheory.Transcendence.MumfordTate.H.FTNoCharacter
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Unramified representations tracked at generic points

Generic but *!not necessarily algebraic!* points. Track by the effect of
Galois on one finite étale solution.

Uses density in the étale fundamental group and a resolvent proof of
"Kummer + PID". Imports privately the latter's ingredients from
NoCharacter; adapts/modifies that source, esp. the Kummer endpoint and
descent. Also analogous embedding loop constructions from EtFieldPath.
-/

noncomputable section

open Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

variable {R A B S Ω G H : Type} [CommRing R] [CommRing A]
  [CommRing B] [CommRing S] [Field Ω]
  {j : R →+* Ω} {i : S →+* Ω}

@[expose] public def fixes (j : R →+* Ω) : Subgroup (Ω ≃+* Ω) where
  carrier := {σ | ∀ r, σ (j r) = j r}
  mul_mem' {σ _} h k r := (congrArg σ (k r)).trans (h r)
  one_mem' _ := rfl
  inv_mem' {σ} h r := σ.injective ((σ.apply_symm_apply _).trans (h r).symm)

public section

lemma fixes_le (f : R →+* S) (h : i.comp f = j) : fixes i ≤ fixes j := by
  subst j
  intro σ h r
  exact h (f r)

@[expose] def conjugate [Algebra R A] (σ : fixes j) (s : Sol j A) : Sol j A :=
  (s.map σ.val.toRingHom).ofEq (RingHom.ext σ.property)

@[simp] lemma conjugate_apply [Algebra R A] (σ : fixes j) (s : Sol j A) (a) :
  conjugate σ s a = σ.val (s a) := rfl

/-- `ρ` is detected by the effect on a single point. -/
@[expose] def Tracked (ρ : fixes j → G) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
    (_ : Algebra.Etale R A) (_ : Module.Finite R A)
    (s : Sol j A),
    ∀ σ τ : fixes j, (∀ a, σ.val (s a) = τ.val (s a)) → ρ σ = ρ τ

variable {ρ : fixes j → G} {π : fixes j → H}

lemma tracked_by [Algebra R A] [Algebra.Etale R A] [Module.Finite R A] (s : Sol j A)
    (h : ∀ σ τ : fixes j, (∀ a, σ.val (s a) = τ.val (s a)) → ρ σ = ρ τ) : Tracked ρ :=
  ⟨A, _, _, inferInstance, inferInstance, s, h⟩

lemma Tracked.mono (h : Tracked ρ) (h' : ∀ σ τ, ρ σ = ρ τ → π σ = π τ) : Tracked π := by
  obtain ⟨A, _, _, _, _, s, hs⟩ := h
  exact tracked_by s fun σ τ e => h' _ _ (hs _ _ e)

lemma Tracked.pair (h : Tracked ρ) (k : Tracked π) : Tracked (fun σ => (ρ σ, π σ)) := by
  obtain ⟨A, _, _, _, _, s, hs⟩ := h
  obtain ⟨B, _, _, _, _, t, ht⟩ := k
  let := j.toAlgebra
  change Sol (algebraMap R Ω) _ at s t
  let u : Sol (algebraMap R Ω) (A ⊗[R] B) := Sol.equivAlgHom.symm
    (Algebra.TensorProduct.lift (Sol.equivAlgHom s) (Sol.equivAlgHom t)
      (fun _ _ => Commute.all ..))
  have : Algebra.Etale R (A ⊗[R] B) := .comp R A _
  have ev (a b) : u (a ⊗ₜ b) = s a * t b := by simp [u]
  refine tracked_by u fun σ τ e => Prod.ext (hs _ _ fun a => ?_) (ht _ _ fun b => ?_)
  · simpa [ev] using e (a ⊗ₜ 1)
  · simpa [ev] using e (1 ⊗ₜ b)

lemma Tracked.restrict (h : Tracked ρ) (f : R →+* S) (h' : i.comp f = j) :
    Tracked (fun σ => ρ (Subgroup.inclusion (fixes_le f h') σ)) := by
  subst j
  obtain ⟨A, _, _, _, _, s, hs⟩ := h
  let := f.toAlgebra
  change Sol (i.comp (algebraMap R S)) _ at s
  refine tracked_by s.extendTensor fun σ τ e => hs _ _ fun a => ?_
  simpa using e (1 ⊗ₜ a)

lemma tracked_root {x : Ω} {t : R} {n : ℕ} [NeZero n]
    (ht : IsUnit t) (hn : IsUnit (n : R)) (hx : x ^ n = j t) :
    Tracked (fun σ : fixes j => σ.val x) := by
  let P : EtRoot R := ⟨n, NeZero.ne _, t, ht, hn⟩
  exact tracked_by (P.lift j x hx) fun σ τ e => by simpa using e P.root

end

variable [IsAlgClosed Ω] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
  [Algebra R A] [Algebra R B]

public theorem fixed_integral (hj : Injective j) {y : Ω}
    (hy : j.IsIntegralElem y) (h : ∀ σ : fixes j, σ.val y = y) : y ∈ Set.range j := by
  let F := FractionRing R
  let := (IsFractionRing.lift (K := F) hj).toAlgebra
  let := j.toAlgebra
  have : IsScalarTower R F Ω := .of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hj r).symm
  obtain ⟨z, rfl⟩ := (Fields.fixed_iff F y).mp fun σ =>
    h ⟨σ.toRingEquiv, (σ.restrictScalars R).commutes⟩
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp hy)
  exact ⟨r, IsScalarTower.algebraMap_apply R F Ω r⟩

public theorem fixed_sol {P : Type} [CommRing P] [Algebra S P] [Module.Finite S P]
    (hj : Injective j) (f : S →+* R) (h : j.comp f = i)
    (s : Sol i P) (hs : ∀ (σ : fixes j) a, σ.val (s a) = s a) :
    ∃ t : Sol f P, ∀ a, j (t a) = s a := by
  subst i
  let := f.toAlgebra
  let := j.toAlgebra
  have int (a : P) : j.IsIntegralElem (s a) := by
    change Sol ((algebraMap R Ω).comp (algebraMap S R)) _ at s
    have := IsIntegral.map (Sol.equivAlgHom s.extendTensor)
      (Algebra.IsIntegral.isIntegral (1 ⊗ₜ a) : IsIntegral R _)
    change IsIntegral R (s a)
    simpa using this
  choose t ht using fun a => fixed_integral hj (int a) (fun σ => hs σ a)
  exact ⟨{
    toFun := t
    map_one' := hj (by simp [ht])
    map_mul' := fun _ _ => hj (by simp [ht])
    map_zero' := hj (by simp [ht])
    map_add' := fun _ _ => hj (by simp [ht])
    commutes' := fun x => hj ((ht _).trans (s.commutes x))
  }, ht⟩

open AlgebraicGeometry

variable {x : (Sp R).GeomPt}

def embed (σ : fixes x.rv) : EtEmbedding x x :=
  .ofRing σ.val.toRingHom (RingHom.ext σ.property)

def loop (x : (Sp R).GeomPt) : fixes x.rv →* EtPath x x where
  toFun σ := (embed σ).path
  map_one' := EtEmbedding.id_path
  map_mul' σ τ := EtEmbedding.comp_path (embed τ) (embed σ)

variable [Algebra.Etale R A] [Module.Finite R A]
  [Algebra.Etale R B] [Module.Finite R B]

omit [IsIntegrallyClosed R] [CharZero R] in
lemma loop_conj (σ : fixes x.rv) (s : Sol x.rv A) :
    (loop x σ).trSol s = conjugate σ s :=
  Sol.ext ((embed σ).path_trSol s)

lemma dense_loop (hx : Injective x.rv) : DenseRange (loop x) := by
  apply EtSite.dense (loop x).range
  intro A _ _ _ _ s hs
  obtain ⟨t, ht⟩ := fixed_sol hx (algebraMap R R) rfl s (by
    intro σ a
    have := hs _ ⟨σ, rfl⟩
    rw [loop_conj] at this
    exact DFunLike.congr_fun this a)
  exact ⟨Sol.equivAlgHom t, Sol.ext ht⟩

lemma get_loop (hx : Injective x.rv) (g : EtPath x x)
    {Y : Type} {f : EtPath x x → Y} (hf : IsLocallyConstant f) :
    ∃ σ : fixes x.rv, f (loop x σ) = f g := by
  obtain ⟨U, o, m, h⟩ := (IsLocallyConstant.iff_exists_open _).mp hf g
  obtain ⟨σ, hσ⟩ := (dense_loop hx).mem_nhds (o.mem_nhds m)
  exact ⟨σ, h _ hσ⟩

open Site.FPath

public lemma full (hj : Injective j) (e : Sol j B → Sol j A)
    (h : ∀ σ s, conjugate σ (e s) = e (conjugate σ s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = e s := by
  let x := OverPoint.ofRing j
  have r : (x.rv : R →+* Ω) = j := OverPoint.rv_ofRing j
  revert hj e
  rw [← r]
  intro hx e h
  refine EtSite.full (x := x) e fun g s => ?_
  obtain ⟨σ, hh⟩ := get_loop hx g ((locallyConstant_trSol (A := A)).prodMk
    (locallyConstant_trSol (A := B)))
  obtain ⟨ha, hb⟩ := Prod.mk.inj hh
  rw [← ha, ← hb, loop_conj, loop_conj]
  exact h σ s

omit [IsIntegrallyClosed R] [CharZero R] in
public lemma faithful (f g : A →ₐ[R] B)
    (h : ∀ s : Sol j B, s.comp f = s.comp g) : f = g := by
  refine EtSite.faithful (x := OverPoint.ofRing j) f g fun s => ?_
  have := DFunLike.congr_fun (h (s.ofEq (OverPoint.rv_ofRing j)))
  exact Sol.ext this

lemma loop_extend [Group G] (hx : Injective x.rv)
    (ρ : fixes x.rv →* G) (h : Tracked ρ) :
    ∃ f : EtPath x x →* G, IsLocallyConstant f ∧ ∀ σ, f (loop x σ) = ρ σ := by
  obtain ⟨A, _, _, _, _, s, hs⟩ := h
  let u (σ : fixes x.rv) := (loop x σ).trSol (A := A)
  let r := ρ ∘ invFun u
  let f (g : EtPath x x) := r (g.trSol (A := A))
  have hr (σ) : r (u σ) = ρ σ := by
    apply hs
    have := congrArg (· s) (invFun_eq (f := u) ⟨σ, rfl⟩)
    change (loop x _).trSol s = (loop x σ).trSol s at this
    rw [loop_conj, loop_conj] at this
    exact DFunLike.congr_fun this
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, locallyConstant_trSol.comp r, hr⟩
  · simpa [u, f] using hr 1
  intro a b
  obtain ⟨σ, e⟩ := get_loop hx a (locallyConstant_trSol (A := A))
  obtain ⟨τ, d⟩ := get_loop hx b (locallyConstant_trSol (A := A))
  change f (b.trans a) = f a * f b
  unfold f
  rw [trSol_trans, ← e, ← d, ← trSol_trans]
  change f (loop x σ * loop x τ) = r (u σ) * r (u τ)
  rw [← map_mul, hr, hr, ← map_mul]
  exact hr _

lemma realize_group [Group G] [Finite G] (hj : Injective j)
    (ρ : fixes j →* G) (h : Tracked ρ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A) (e : G ≃ Sol j A),
      ∀ σ i, conjugate σ (e i) = e (ρ σ * i) := by
  let x := OverPoint.ofRing j
  have r : (x.rv : R →+* Ω) = j := OverPoint.rv_ofRing j
  revert hj ρ
  rw [← r]
  intro hx ρ h
  obtain ⟨f, hf, hf'⟩ := loop_extend (x := x) hx ρ h
  let act := (MulAction.toPermHom G G).comp f
  obtain ⟨A, _, _, _, _, e, he⟩ := EtSite.realize act (hf.comp (MulAction.toPermHom G G))
  refine ⟨A, _, _, inferInstance, inferInstance, e, fun σ i => ?_⟩
  rw [← hf']
  exact (loop_conj (x := x) σ _).symm.trans (he _ _)

/-! ## Kummer character theorem

Adapting `shift_zero` and `desc_solution` from NoCharacter.
-/

open OAI.NumberTheory.Transcendence.MumfordTate.H.FT Multiplicative

variable [IsBezout R] {ℓ : ℕ} [NeZero ℓ] {ζ : R}

omit [IsDomain R] [IsIntegrallyClosed R] [CharZero R] in
lemma unit_root [IsDomain S] [Algebra R S] (u : ZMod ℓ → B →ₐ[R] S)
    (hu : Injective u) (inj : Injective (algebraMap R S))
    {T : Type} (σ : T → S →ₐ[R] S) (c : T → ZMod ℓ)
    (h : ∀ τ i b, σ τ (u i b) = u (c τ + i) b)
    (desc : ∀ x, (∀ τ, σ τ x = x) → x ∈ Set.range (algebraMap R S))
    (hζ : IsPrimitiveRoot ζ ℓ) :
    ∃ (r : R) (y : S), IsUnit r ∧ y ^ ℓ = algebraMap R S r ∧
      ∀ τ, (c τ = 0 ↔ σ τ y = y) := by
  have hz := hζ.map_of_injective inj
  have hl := Nat.sub_add_cancel (NeZero.one_le (n := ℓ))
  have mixed (a b) : res u ζ a ^ (ℓ-1) * res u ζ b ∈ Set.range (algebraMap R S) := by
    apply desc
    intro t
    have e := res_eigen u hζ (σ t) (c t) (h t)
    rw [map_mul, map_pow, e, e, mul_pow, mul_mul_mul_comm, ← pow_succ, hl,
      pow_right_comm, hz.pow_eq_one, one_pow, one_mul]
  obtain ⟨b, hb⟩ := res_unit u hu inj ζ mixed
  obtain ⟨r, hr⟩ := mixed b b
  rw [← pow_succ, hl] at hr
  have hb' : IsUnit (algebraMap R S r) := hr.symm ▸ hb.pow ℓ
  obtain ⟨z, hz'⟩ := isUnit_iff_exists_inv.mp hb'
  obtain ⟨r', rfl⟩ := desc z fun t => hb'.mul_left_cancel (by
    rw [hz']; simpa using congrArg (σ t) hz')
  have : r * r' = 1 := inj (by rw [map_mul, hz', map_one])
  refine ⟨r, _, isUnit_iff_exists_inv.mpr ⟨_, this⟩, hr.symm, fun τ => ?_⟩
  rw [res_eigen u hζ _ _ (h τ)]
  constructor
  · intro e; simp [e]
  · intro e
    rw [← ZMod.natCast_zmod_val (c τ)]
    exact (ZMod.natCast_eq_zero_iff ..).mpr (hz.dvd_of_pow_eq_one _
      (hb.mul_right_cancel (by rw [one_mul]; exact e)))

omit [IsIntegrallyClosed R] in
public theorem Tracked.kummer (hj : Injective j) (hζ : IsPrimitiveRoot ζ ℓ)
    {ρ : fixes j →* Multiplicative (ZMod ℓ)} (h : Tracked ρ) :
    ∃ (r : R) (y : Ω), IsUnit r ∧ y ^ ℓ = j r ∧
      ∀ σ, (ρ σ = 1 ↔ σ.val y = y) := by
  obtain ⟨B, _, _, _, _, e, he⟩ := realize_group hj ρ h
  let := j.toAlgebra
  let v (i) := Sol.equivAlgHom (e (ofAdd i))
  let S := integralClosure R Ω
  let act (σ : fixes j) : S →ₐ[R] S :=
    let τ : Ω →ₐ[R] Ω := ⟨σ.val.toRingHom, σ.property⟩
    (τ.comp S.val).codRestrict S fun x => IsIntegral.map τ x.property
  let u (i) := (v i).codRestrict S fun b =>
    IsIntegral.map (v i) (Algebra.IsIntegral.isIntegral b)
  have hu : Injective u := fun _ _ eq => ofAdd.injective (e.injective (Sol.ext fun b => by
    have := congrArg Subtype.val (DFunLike.congr_fun eq b)
    exact this))
  have hi : Injective (algebraMap R S) := fun _ _ eq => hj (congrArg Subtype.val eq)
  obtain ⟨r, y, hr, hy, he'⟩ := unit_root u hu hi act (fun σ => toAdd (ρ σ))
    (fun σ i b => Subtype.ext (by have := DFunLike.congr_fun (he σ (ofAdd i)) b; exact this))
    (fun x hx => by
      obtain ⟨r, hr⟩ := fixed_integral hj (y := x) x.property
        (fun σ => congrArg Subtype.val (hx σ))
      exact ⟨r, Subtype.ext hr⟩) hζ
  exact ⟨r, y, hr, congrArg Subtype.val hy, fun σ => (he' σ).trans Subtype.ext_iff⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
