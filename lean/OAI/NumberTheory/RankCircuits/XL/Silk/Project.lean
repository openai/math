module
public import OAI.NumberTheory.RankCircuits.XL.Silk.OnRing
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Quotients -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


universe u
variable {F : Type u} [Field F]
variable {A B : Type*} [CommRing A] [CommRing B]
variable {R S I J : Span F} {π : F → A} {x y : F}

/-- Abstract quotient. -/
structure Projects (R I : Span F) (π : F → A) : Prop extends OnRing R π where
  le : I ≤ R
  ker : ∀ x ∈ R, π x = 0 ↔ x ∈ I
  onto : ∀ a, ∃ x ∈ R, π x = a

namespace Projects
variable (p : Projects R I π)
include p

lemma vanishes (h : x ∈ I) : π x = 0 :=
  (p.ker x (p.le h)).mpr h

lemma same (hx : x ∈ R) (hy : y ∈ R) : π x = π y ↔ x-y ∈ I := by
  rw [←sub_eq_zero,←p.sub hx hy,p.ker _ (sub_mem hx hy)]

lemma nontrivial (proper : ¬1 ≤ I) : Nontrivial A :=
  ⟨1,0,fun e => proper (Span.one_le.mpr ((p.ker _ p.box.one_mem).mp (p.one.trans e)))⟩

lemma map {ρ : F → B} (q : Projects S J ρ) (le : R ≤ S) (h : I ≤ J) :
    ∃ f : A →+* B, ∀ x ∈ R, f (π x) = ρ x :=
  p.desc p.onto (q.restrict p.box le) (fun _ hx e => q.vanishes (h ((p.ker _ hx).mp e)))
end Projects

lemma Box.projects_quotient (r : Box R) (p : Pocket R I) :
    ∃ π : F → (r.ring ⧸ p.ideal r), Projects R I π := by
  obtain ⟨π,a,e⟩ := r.flatten (Ideal.Quotient.mk (p.ideal r))
  refine ⟨π,a,p.le,fun x hx => ?_,fun b => ?_⟩
  · rw [e x hx,Ideal.Quotient.eq_zero_iff_mem]
    rfl
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x,x.prop,e _ x.prop⟩

lemma Box.projects (r : Box R) (p : Pocket R I) :
    ∃ (C : Type u) (_ : CommRing C) (π : F → C), Projects R I π :=
  ⟨_,_,r.projects_quotient p⟩

lemma MaxAt.projects (m : MaxAt R I) :
    ∃ (k : Type u) (_ : Field k) (π : F → k), Projects R I π := by
  have := (m.box.maximal_ideal m.pocket).mpr m
  exact ⟨_,Ideal.Quotient.field _,m.box.projects_quotient m.pocket⟩

lemma OnRing.subring (a : OnRing R π) (T : Subring A) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ R ∧ π x ∈ T := by
  let S := Span.ofPred (fun x => x ∈ R ∧ π x ∈ T)
    ⟨zero_mem _,by rw [a.zero]; exact T.zero_mem⟩ (by
      rintro _ _ ⟨x,h⟩ ⟨y,k⟩
      exact ⟨sub_mem x y,by rw [a.sub x y]; exact T.sub_mem h k⟩)
  have m x : x ∈ S ↔ x ∈ R ∧ π x ∈ T := Span.mem_ofPred
  refine ⟨S,⟨Span.one_le.mpr ((m _).mpr
    ⟨a.box.one_mem,by rw [a.one]; exact T.one_mem⟩), Span.mul_le.mpr ?_⟩,m⟩
  simp only [m]
  rintro _ _ ⟨x,h⟩ ⟨y,k⟩
  exact ⟨a.box.mul_mem x y,by rw [a.mul x y]; exact T.mul_mem h k⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
