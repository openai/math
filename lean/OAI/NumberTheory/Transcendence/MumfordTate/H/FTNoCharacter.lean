module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import OAI.NumberTheory.Transcendence.Shared.UnramExt
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # A path criterion via Kummer theory

For R a Bézout domain of characteristic zero with a primitive ℓ-th root of unity,
if every unit is ℓ-divisible, then the étale fundamental group of Spec R has no
nontrivial continuous characters into ℤ/ℓℤ.

We give a direct argument. Represent the character as the action on solutions
of a finite étale algebra B. Over the algebraic closure of the fraction field,
take the resolvent, weighted by powers of the root of unity.
Its image is a finite rank-one R-module in the absolute integral closure,
thus principal. The values generate the unit ideal upstairs, by étaleness.
So the generator to the ℓ-th power is a unit downstairs; hence itself
belongs to R. Thus Galois acts trivially on the solutions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

@[expose] public def Silent (X : Scheme.{0}) (ℓ : ℕ) : Prop :=
  ∃ x : X.GeomPt, ∀ f : EtPath x x → ZMod ℓ, IsLocallyConstant f →
    (∀ g h, f (g.trans h) = f g + f h) → ∀ g, f g = 0

variable {R : Type} [CommRing R] {ℓ : ℕ} [NeZero ℓ] {ζ : R}

section Resolvent
variable {B S : Type} [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
  (u : ZMod ℓ → B →ₐ[R] S)

/-- The resolvent. -/
def res (ζ : R) : B →ₗ[R] S :=
  ∑ i : ZMod ℓ, ζ ^ (-i).val • (u i).toLinearMap

lemma res_apply (b) :
    res u ζ b = ∑ i : ZMod ℓ, (algebraMap R S ζ)^(-i).val * u i b := by
  simp [res,Algebra.smul_def]

lemma res_eigen (hζ : IsPrimitiveRoot ζ ℓ)
    (σ : S →ₐ[R] S) (j : ZMod ℓ) (h : ∀ i b, σ (u i b) = u (j+i) b) (b : B) :
    σ (res u ζ b) = (algebraMap R S ζ)^j.val * res u ζ b := by
  rw [res_apply, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i ↦ ?_
  rw [map_mul, map_pow, σ.commutes, h, Equiv.coe_addLeft, ← mul_assoc]
  congr 1
  rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
  congr 1
  calc
    ζ ^ (-i).val = ζ ^ (j + -(j+i)).val := by rw [show j + -(j+i) = -i by abel]
    _ = _ := by
      rw [ZMod.val_add, ← pow_add]
      simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (j.val + (-(j+i)).val)

variable [IsDomain S] [Algebra.Etale R B]

lemma res_primitive (hu : Injective u) (ζ : R)
    {T : Type} [CommRing T] [IsDomain T] (φ : S →+* T) :
    ∃ b : B, φ (res u ζ b) ≠ 0 := by
  let v (i : ZMod ℓ) : B →* T := (φ.comp (u i).toRingHom).toMonoidHom
  have hv : Injective v := by
    intro i j e
    refine hu (Algebra.FormallyUnramified.ext_of_idem φ ?_ (DFunLike.congr_fun e))
    rintro x hx hx0
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hx with rfl|rfl
    · rfl
    · simp at hx0
  by_contra! h
  have li : LinearIndependent T (fun i => (v i : B → T)) :=
    (linearIndependent_monoidHom B T).comp v hv
  let c (i : ZMod ℓ) := φ ((algebraMap R S ζ)^(-i).val)
  have rel : ∑ i, c i • (v i : B → T) = 0 := by
    funext b
    simpa [c,v,res_apply] using h b
  simpa [c] using (Fintype.linearIndependent_iff.mp li) c rel 0

variable [Module.Finite R B] [IsBezout R]

lemma res_unit (hu : Injective u) (inj : Injective (algebraMap R S)) (ζ : R)
    (mixed : ∀ a b, res u ζ a ^ (ℓ-1) * res u ζ b ∈ Set.range (algebraMap R S)) :
    ∃ b, IsUnit (res u ζ b) := by
  obtain ⟨a, ha⟩ := res_primitive u hu ζ (RingHom.id S)
  let c := res u ζ a ^ (ℓ-1)
  have hc : c ≠ 0 := pow_ne_zero _ ha
  choose v hv using mixed a
  change ∀ b, algebraMap R S (v b) = c * res u ζ b at hv
  let f : B →ₗ[R] R :=
    { toFun := v
      map_add' := fun x y ↦ inj (by simp [hv,mul_add])
      map_smul' := fun r x ↦ inj (by rw [hv,map_smul,smul_eq_mul,map_mul,hv,mul_smul_comm, Algebra.smul_def]; rfl) }
  have := IsBezout.isPrincipal_of_FG f.range (Submodule.fg_range f)
  obtain ⟨b, hb⟩ := Submodule.IsPrincipal.generator_mem f.range
  refine ⟨b, ?_⟩
  by_contra H
  obtain ⟨m, hm, H⟩ := exists_max_ideal_of_mem_nonunits H
  let q := Ideal.Quotient.mk m
  obtain ⟨d, hd⟩ := res_primitive u hu ζ q
  obtain ⟨t, ht⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd f.range).mp
    (Set.mem_range_self (f := f) d)
  rw [← hb] at ht
  have : res u ζ d = res u ζ b * algebraMap R S t :=
    mul_left_cancel₀ hc (by rw [← mul_assoc, ← hv, ← hv, ← map_mul]; exact congrArg _ ht)
  have hq : q (res u ζ b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr H
  exact hd (by rw [this, map_mul, hq, zero_mul])

lemma shift_zero (hu : Injective u) (inj : Injective (algebraMap R S))
    {T : Type} (σ : T → S →ₐ[R] S) (j : T → ZMod ℓ)
    (h : ∀ τ i b, σ τ (u i b) = u (j τ + i) b)
    (desc : ∀ x, (∀ τ, σ τ x = x) → x ∈ Set.range (algebraMap R S))
    (hζ : IsPrimitiveRoot ζ ℓ)
    (hd : ∀ r : R, IsUnit r → ∃ s : R, s^ℓ = r)
    (τ : T) : j τ = 0 := by
  have hz := hζ.map_of_injective inj
  have hl := Nat.sub_add_cancel (NeZero.one_le (n := ℓ))
  have mixed (a b) : res u ζ a ^ (ℓ-1) * res u ζ b ∈ Set.range (algebraMap R S) := by
    apply desc
    intro t
    have e := res_eigen u hζ (σ t) (j t) (h t)
    rw [map_mul, map_pow, e, e, mul_pow, mul_mul_mul_comm, ← pow_succ, hl,
      pow_right_comm, hz.pow_eq_one, one_pow, one_mul]
  obtain ⟨b, hb⟩ := res_unit u hu inj ζ mixed
  let y := res u ζ b
  obtain ⟨r, hr⟩ := mixed b b
  rw [← pow_succ, hl] at hr
  change algebraMap R S r = y^ℓ at hr
  have hb' : IsUnit (algebraMap R S r) := hr.symm ▸ hb.pow ℓ
  obtain ⟨z, hz'⟩ := isUnit_iff_exists_inv.mp hb'
  obtain ⟨r', rfl⟩ := desc z fun t ↦ hb'.mul_left_cancel (by
    rw [hz']; simpa using congrArg (σ t) hz')
  have : r*r' = 1 := inj (by rw [map_mul, hz', map_one])
  obtain ⟨s, rfl⟩ := hd r' (isUnit_iff_exists_inv.mpr ⟨r, mul_comm r' r |>.trans this⟩)
  have eq : (y * algebraMap R S s)^ℓ = 1 := by
    rw [mul_pow, ← hr, ← map_pow, hz']
  obtain ⟨n, _, hn⟩ := hz.eq_pow_of_pow_eq_one eq
  have e := congrArg (σ τ) hn
  rw [map_pow, map_mul, AlgHom.commutes, AlgHom.commutes, hn,
    res_eigen u hζ _ _ (h τ) b, mul_assoc] at e
  have : algebraMap R S ζ ^ (j τ).val = 1 := by
    have : IsUnit (y * algebraMap R S s) := hn ▸ (hz.isUnit (NeZero.ne _)).pow n
    exact this.mul_right_cancel (by rw [one_mul]; exact e.symm)
  rw [← ZMod.natCast_zmod_val (j τ)]
  exact (ZMod.natCast_eq_zero_iff ..).mpr (hz.dvd_of_pow_eq_one _ this)

end Resolvent

variable [IsBezout R] (hζ : IsPrimitiveRoot ζ ℓ)
  (hd : ∀ r : R, IsUnit r → ∃ s : R, s^ℓ = r)

include hζ hd

lemma desc_solution {Ω B : Type} [Field Ω] [Algebra R Ω]
    (inj : Injective (algebraMap R Ω))
    (desc : ∀ y : Ω, _root_.IsIntegral R y →
      (∀ σ : Ω →ₐ[R] Ω, σ y = y) → y ∈ Set.range (algebraMap R Ω))
    [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (v : ZMod ℓ → B →ₐ[R] Ω) (hv : Injective v)
    (h : ∀ σ : Ω →ₐ[R] Ω, ∃ j, ∀ i b, σ (v i b) = v (j+i) b) :
    ∃ s : B →ₐ[R] R, ∀ b, algebraMap R Ω (s b) = v 0 b := by
  let S := integralClosure R Ω
  let act (σ : Ω →ₐ[R] Ω) : S →ₐ[R] S :=
    (σ.comp S.val).codRestrict S fun x => IsIntegral.map σ x.property
  let u (i) := (v i).codRestrict S fun b =>
    IsIntegral.map (v i) (Algebra.IsIntegral.isIntegral b)
  have hu : Injective u := fun _ _ e => hv (AlgHom.ext fun b =>
    congrArg Subtype.val (DFunLike.congr_fun e b))
  have hi : Injective (algebraMap R S) := fun _ _ e => inj (congrArg Subtype.val e)
  choose j hj using h
  have hz : ∀ σ, j σ = 0 := by
    refine shift_zero u hu hi act j (fun σ i b => Subtype.ext (hj σ i b)) ?_ hζ hd
    intro x hx
    obtain ⟨r, hr⟩ := desc x x.property (fun σ => congrArg Subtype.val (hx σ))
    exact ⟨r, Subtype.ext hr⟩
  choose t ht using fun b => desc (v 0 b) (u 0 b).property fun σ => by rw [hj, hz, add_zero]
  exact ⟨{
    toFun := t
    map_one' := inj (by simp [ht])
    map_mul' := fun _ _ => inj (by simp [ht])
    map_zero' := inj (by simp [ht])
    map_add' := fun _ _ => inj (by simp [ht])
    commutes' := fun _ => inj (by simp [ht]) }, ht⟩

variable [IsDomain R]

lemma silent_of_field (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (inj : Injective (algebraMap R Ω))
    (desc : ∀ y : Ω, _root_.IsIntegral R y →
      (∀ σ : Ω →ₐ[R] Ω, σ y = y) → y ∈ Set.range (algebraMap R Ω)) :
    Silent (Sp R) ℓ := by
  let x := OverPoint.ofRing (algebraMap R Ω)
  refine ⟨x, fun f hc hf g ↦ ?_⟩
  let act : EtPath x x →* Equiv.Perm (ZMod ℓ) :=
    { toFun := fun h => Equiv.addLeft (f h)
      map_one' := by
        have : f 1 = 0 := by simpa using (show f 1 + f 1 = f (1*1) from (hf 1 1).symm)
        ext
        simp [this]
      map_mul' := fun a b => Equiv.ext fun i => by
        change f (b.trans a) + i = f a + (f b + i)
        rw [hf, add_comm (f b), add_assoc] }
  obtain ⟨B, _, _, _, _, e, he⟩ := EtSite.realize act (hc.comp Equiv.addLeft)
  change ∀ h i, Site.FPath.trSol h (e i) = e (f h + i) at he
  have rv : x.rv = algebraMap R Ω := OverPoint.rv_ofRing _
  let v (i) : B →ₐ[R] Ω := Sol.equivAlgHom ((e i).ofEq rv)
  have hv : Injective v := fun _ _ h => e.injective (by have := DFunLike.congr_fun h; exact Sol.ext this)
  obtain ⟨s, hs⟩ := desc_solution hζ hd inj desc v hv (by
    intro σ
    let k : EtEmbedding x x := ⟨σ.toRingHom, by
      change Sp.map σ.toRingHom ≫ Sp.map _ = Sp.map _
      rw [← Sp.map_comp]
      exact congrArg _ (RingHom.ext σ.commutes)⟩
    refine ⟨f k.path, fun i b ↦ ?_⟩
    change k.hom (e i b) = e _ b
    rw [← k.path_trSol, he])
  have sec : (EtSite.evalSelf x).comp s = e 0 := Sol.ext fun b =>
    (DFunLike.congr_fun rv _).trans (hs b)
  have t := g.trSol_comp (EtSite.evalSelf x) s
  rwa [Site.FPath.trSol_evalSelf, sec, he, add_zero, e.injective.eq_iff] at t

public lemma silent_of_bezout [CharZero R] : Silent (Sp R) ℓ := by
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  have inj := (algebraMap F Ω).injective
  apply silent_of_field hζ hd Ω
  · rw [IsScalarTower.algebraMap_eq R F]
    exact inj.comp (IsFractionRing.injective R F)
  intro y hy h
  obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := F) y).mpr fun σ =>
    h (σ.toAlgHom.restrictScalars R)
  have hz : IsIntegral R z := (isIntegral_algHom_iff
    (IsScalarTower.toAlgHom R F Ω) inj).mp hy
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  exact ⟨r, (IsScalarTower.algebraMap_apply R F Ω r).trans
    (congrArg (algebraMap F Ω) hr)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
