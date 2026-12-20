module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe

/-!
# Preliminary CX action

Transport radicals. Before descending to CV.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {p : Primes} {n : ℕ} {w : V p} {x : X}

namespace Radicals

variable {a : CX}

structure Extend (a : CX) (f : Ω →+* Ω) : Prop where
  lift (x : X) : f (liftX x) = liftX (a • x)

private lemma extend_aux {L : Type} [Field L] [IsAlgClosed L] (i : X →+* L) :
    ∃ f : Ω →+* L, ∀ x, f (liftX x) = i x := by
  let := i.toAlgebra
  let g : Ω →ₐ[X] L := IsAlgClosed.lift
  exact ⟨g.toRingHom,g.commutes⟩

lemma extend (a : CX) : ∃ f, Extend a f := by
  obtain ⟨f,h⟩ := extend_aux (liftX.comp (companion a))
  exact ⟨f,⟨h⟩⟩

variable {f : Ω →+* Ω}

def Extend.bulk (h : Extend a f) : Bulk →+ Bulk :=
  MonoidHom.toAdditive <| QuotientGroup.map _ _ (Units.map f.toMonoidHom) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map (companion a).toMonoidHom x, Units.ext (h.lift x).symm⟩)

lemma Extend.has (h : Extend a f) {u} (hu : Has n u x) :
    Has n (h.bulk u) (a • x) := by
  obtain ⟨z,rfl,e⟩ := hu
  refine ⟨Units.map f.toMonoidHom z, rfl, ?_⟩
  change (f z)^n = _
  rw [← map_pow,e,h.lift]

lemma extendV [Weighted] (p : Primes) (a : CX) :
    ∃ f : V p →+ V p, ∀ {n w x}, Rep n w x → Rep n (f w) (a • x) := by
  obtain ⟨g,h⟩ := extend a
  have lift (w : V p) : h.bulk (forget w) ∈ Set.range (forget (p := p)) := by
    obtain ⟨N,hN,k,x,r,t⟩ := at_cover w
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨M,hM,e⟩ := smul_level a N
    exact (forget_range _).mpr ⟨M,hM,k,a • x,h.has (rep_iff.mp r),t.smul e⟩
  choose f hf using lift
  let F : V p →+ V p :=
    { toFun := f
      map_zero' := forget_injective (by rw [hf,map_zero,map_zero])
      map_add' := fun _ _ => forget_injective (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  refine ⟨F, fun {n w x} r => ?_⟩
  rw [rep_iff]
  exact (hf w).symm ▸ h.has (rep_iff.mp r)

end Radicals

namespace FieldChart

variable [Weighted]

def furl (a : CX) : V p →+ V p := (Radicals.extendV p a).choose

end FieldChart

lemma Rep.furl [Weighted] (h : Rep n w x) (a : CX) :
    Rep n (furl a w) (a • x) := (Radicals.extendV p a).choose_spec h

namespace FieldChart

variable [Weighted]

lemma furl_one (w : V p) : furl 1 w = w := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  have h := r.furl 1
  rw [one_smul] at h
  exact h.unique r (pow_ne_zero k p.2.ne_zero)

lemma furl_mul (a b : CX) (w : V p) : furl (a*b) w = furl a (furl b w) := by
  obtain ⟨_,_,k,_,r,_⟩ := at_cover w
  have h := r.furl (a*b)
  rw [mul_smul] at h
  exact h.unique ((r.furl b).furl a) (pow_ne_zero k p.2.ne_zero)

lemma respects_of_ker (p : Primes)
    (ker : ∀ a, cxCV a = 1 → ∀ w : V p, furl a w = w) :
    Respects (companionV p) := by
  apply Classical.epsilon_spec
  choose u hu using surjective_cxCV
  have cong (a b : CX) (e : cxCV a = cxCV b) : furl a = (furl b : AddMonoid.End (V p)) := by
    apply AddMonoidHom.ext
    intro w
    rw [← ker (a*b⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel]) (furl b w),
      ← furl_mul,inv_mul_cancel_right]
  let f : CV →* AddMonoid.End (V p) :=
    { toFun := fun a => furl (u a)
      map_one' := AddMonoidHom.ext (ker _ (hu 1))
      map_mul' := fun a b =>
        (cong _ (u a * u b) (by rw [hu,map_mul,hu,hu])).trans
          (AddMonoidHom.ext (furl_mul _ _)) }
  refine ⟨f, fun {_ w} {_} r a => ?_⟩
  change Rep _ (furl (u _) w) _
  rw [cong _ a (hu _)]
  exact r.furl a

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
