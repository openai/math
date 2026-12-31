module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Convention
import Mathlib.FieldTheory.PerfectClosure

/-!
# Realizing the admissible trait point
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R}

namespace Disk

open Polynomial

variable (d : Disk S)

-- Compare `exists_perfect_homeomorph` in AG.PerfectionPoint.
lemma envelope :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (f : d.A →ₐ[R.k] B), Function.Injective f ∧
      ∀ y : B, ∃ (x : d.A) (m : ℕ), y ^ (R.p ^ m) = f x := by
  have := d.domain
  have := ZeroCast.charP d.A R.p
  let r := PerfectClosure.of d.A R.p
  let := (r.comp (algebraMap R.k d.A)).toAlgebra
  refine ⟨CommAlgCat.of R.k (PerfectClosure d.A R.p),
    inferInstanceAs (PerfectRing (PerfectClosure d.A R.p) R.p),
    { r with commutes' := fun _ => rfl }, ?_, ?_⟩
  · intro x y h
    obtain ⟨n,e⟩ := (PerfectClosure.mk_eq_iff d.A R.p (0,x) (0,y)).mp h
    exact (frobenius_inj d.A R.p).iterate _ e
  · change ∀ y : PerfectClosure d.A R.p, ∃ (x : d.A) (m : ℕ), y ^ (R.p ^ m) = r x
    intro y
    obtain ⟨⟨m,x⟩,rfl⟩ := PerfectClosure.mk_surjective d.A R.p y
    exact ⟨x,m,by rw [← iterate_frobenius,PerfectClosure.iterate_frobenius_mk]⟩

lemma proj_bij (B : R.Alg) [PerfectRing B R.p] :
    Function.Bijective (core.proj R.p B).hom :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

lemma realizes : ∃ b f, d.Realizes b f := by
  obtain ⟨B,_,f,fi,fr⟩ := d.envelope
  let e := AlgEquiv.ofBijective (core.proj R.p B).hom (proj_bij B)
  let g : d.A →ₐ[R.k] R.Coord B := e.symm.toAlgHom.comp f
  have a : Allowed (g d.π) (fun i => g (d.q i)) (S := S) := by
    intro _ h z
    funext i
    change (core.map R.p h).hom (g (d.q i)) = 0
    change (core.map R.p h).hom (g d.π) = 0 at z
    obtain ⟨x,hx⟩ := d.small i
    rw [hx,map_mul,map_mul,z,zero_mul]
  exact ⟨⟨B,_,_,a⟩,f,fi,‹PerfectRing B R.p›,fr,
    e.apply_symm_apply _, fun _ => e.apply_symm_apply _⟩

lemma approx (x : d.A) (n : ℕ) :
    ∃ P : R.k[X], d.π ^ n ∣ x - aeval d.π P := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨r,y,e⟩ := d.residue x
    obtain ⟨P,hP⟩ := ih y
    refine ⟨C r + X * P, ?_⟩
    rw [map_add,map_mul,aeval_C,aeval_X,← sub_sub,e,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hP

namespace Realizes
variable {d} {b : TraitPoint S} {f : d.A →ₐ[R.k] b.B} (h : d.Realizes b f)
include h

lemma admissible : b.Admissible := by
  have := d.domain
  have := h.perfect
  have := h.injective.nontrivial
  have := ZeroCast.charP b.B R.p
  have ddiv (x : b.B) (m : ℕ) : x ∣ x ^ (R.p ^ m) :=
    dvd_pow_self _ (pow_ne_zero _ (Fact.out : R.p.Prime).ne_zero)
  have ne (x : b.B) (hx : x ≠ 0) : ∃ (a : d.A) (m : ℕ), a ≠ 0 ∧ x ^ (R.p ^ m) = f a := by
    obtain ⟨a,m,e⟩ := h.root x
    refine ⟨_,_,fun z => hx ((iterateFrobeniusEquiv _ R.p m).injective ?_),e⟩
    rw [map_zero,iterateFrobeniusEquiv_apply,iterateFrobenius_def,e,z,map_zero]
  have : NoZeroDivisors b.B := by
    constructor
    intro x y e
    by_contra! z
    obtain ⟨a,m,an,ea⟩ := ne x z.1
    obtain ⟨b,n,bn,eb⟩ := ne y z.2
    apply mul_ne_zero an bn
    apply h.injective
    rw [map_mul,← ea,← eb,map_zero]
    exact zero_dvd_iff.mp (e ▸ mul_dvd_mul (ddiv x m) (ddiv y n))
  refine ⟨h.perfect,NoZeroDivisors.to_isDomain _, ?_, ?_, ?_, ?_⟩
  · rw [h.param]
    exact fun z => d.nonzero (h.injective (z.trans (map_zero f).symm))
  · rw [h.param,isUnit_iff_exists_inv]
    rintro ⟨x,e⟩
    obtain ⟨a,m,ea⟩ := h.root x
    have z : d.π ^ (R.p ^ m) * a = 1 := by
      apply h.injective
      rw [map_mul,map_pow,← ea,← mul_pow,e,one_pow,map_one]
    apply d.nonunit
    rw [isUnit_iff_dvd_one]
    exact (dvd_pow_self _ (pow_ne_zero m (Fact.out : R.p.Prime).ne_zero)).trans ⟨a,z.symm⟩
  · intro x hx
    obtain ⟨a,m,an,e⟩ := ne x hx
    obtain ⟨n,c,s⟩ := d.division a an
    refine ⟨n,(ddiv x m).trans ⟨f c,?_⟩⟩
    rw [e,h.param,← map_pow,s,map_mul]
  · intro x n
    obtain ⟨a,m,e⟩ := h.root x
    obtain ⟨P,c,s⟩ := d.approx a (n * R.p ^ m)
    let F := iterateFrobeniusEquiv b.B R.p m
    have Fpow (x) : F x = x ^ (R.p ^ m) := iterateFrobeniusEquiv_apply ..
    obtain ⟨y,fy⟩ := F.surjective (aeval b.π P)
    refine ⟨y,m,P,⟨F.symm (f c),?_⟩,(Fpow y).symm.trans fy⟩
    apply F.injective
    rw [map_sub,map_mul,F.apply_symm_apply,fy,Fpow,e,Fpow,h.param,
      ← pow_mul,aeval_algHom_apply,← map_sub,s,map_mul,map_pow]

lemma spells (N : Precision S) (T : Trait S)
    (ht : ∀ i, N i = none → d.q i = T.eval d.π i) :
    ∃ U : Trait S, (∀ i, N i = none → U.q i = T.q i) ∧
      ∃ e, Matches b.backdrop U N e := by
  have pick (i) : ∃ (P : R.k[X]) (c : d.A),
      (N i = none → P = T.q i) ∧ P.eval 0 = 0 ∧
      d.q i = aeval d.π P + Precision.power d.π (N i) * c := by
    cases en : N i with
    | none =>
      exact ⟨_,0,fun _ => rfl,T.vanishes _,by rw [mul_zero,add_zero]; exact ht i en⟩
    | some n =>
      obtain ⟨x,ex⟩ := d.small i
      obtain ⟨P,c,e⟩ := d.approx x n
      refine ⟨X * P,d.π * c,by simp,by simp,?_⟩
      rw [map_mul,aeval_X,ex,Precision.power,mul_left_comm (d.π ^ _),← mul_add,← e]
      simp
  choose P c ep hp hc using pick
  let U : Trait S := ⟨P,hp⟩
  have := h.perfect
  let g := (core.proj R.p b.B).hom
  choose z hz using fun i => (proj_bij b.B).surjective (f (c i))
  have fwd : b.q = U.adjust N b.t z := by
    funext i
    apply (proj_bij b.B).injective
    have gt : g b.t = f d.π := h.param
    refine (h.tag i).trans ?_
    change _ = g (aeval b.t (P i) + Precision.power b.t (N i) * z i)
    rw [hc,map_add,map_mul,map_add,map_mul,
      ← aeval_algHom_apply,← aeval_algHom_apply,gt]
    have gz : g (z i) = _ := hz i
    rw [gz]
    cases N i <;> simp [Precision.power,gt]
  refine ⟨U,ep,ofPoint z,?_⟩
  intro _ u
  exact (congrArg (S.inputs.map u) fwd).trans (U.map_adjust ..)

end Realizes
end Disk

public theorem diskReady : DiskReady :=
  fun d => ⟨d.realizes,fun _ _ h => ⟨h.admissible,h.spells⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
