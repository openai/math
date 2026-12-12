module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Chart

/-!
# Arbitrary section coordinates

Not necessarily sending zero to zero. Making it so amounts to a
single translation on the original labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Function

variable {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

structure SectionChart (i : K →+ X) (p : X →+ Q) (s : Q → X) (e : X ≃ Q × K) : Prop where
  fst (x : X) : (e x).1 = p x
  back (q : Q) (k : K) : e.symm (q,k) = s q + i k

namespace SectionChart

variable {i : K →+ X} {p : X →+ Q} {s : Q → X} {e : X ≃ Q × K}
  (c : SectionChart i p s e)

def based (_c : SectionChart i p s e) : X ≃ Q × K :=
  (Equiv.addRight (s 0)).trans e

include c

lemma lift (q : Q) : p (s q) = q := by
  have a := c.fst (e.symm (q,0))
  rw [e.apply_symm_apply, c.back, map_zero, add_zero] at a
  exact a.symm

lemma rebased : SectionChart i p (fun q => s q - s 0) c.based where
  fst x := by
    change (e (x + s 0)).1 = _
    rw [c.fst, map_add, c.lift, add_zero]
  back q k := by
    simp [based, c.back, sub_eq_add_neg, add_right_comm]

lemma back_zero (k : K) : c.based.symm (0,k) = i k := by
  rw [c.rebased.back, sub_self, zero_add]

lemma good : GoodChart c.based where
  zero := by
    apply c.based.symm.injective
    rw [Equiv.symm_apply_apply]
    exact ((c.back_zero 0).trans i.map_zero).symm
  add x y := by simp only [c.rebased.fst, map_add]
  translate x k := by
    obtain ⟨⟨q,l⟩,rfl⟩ := c.based.symm.surjective x
    have add : c.based.symm (q,l) + i k = c.based.symm (q,l+k) := by
      rw [c.rebased.back, c.rebased.back, map_add, add_assoc]
    rw [c.back_zero, add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma incl : c.good.incl = i := DFunLike.ext _ _ c.back_zero

lemma proj : c.good.proj = p := DFunLike.ext _ _ c.rebased.fst

omit c

theorem exists_of_exact (hi : Injective i) (he : Exact i p) (hs : ∀ q, p (s q) = q) :
    ∃ e, SectionChart i p s e := by
  let f (b : Q × K) := s b.1 + i b.2
  have proj b : p (f b) = b.1 := by rw [map_add, hs, he.apply_apply_eq_zero, add_zero]
  have inj : Injective f := by
    rintro ⟨q,k⟩ ⟨r,l⟩ h
    have h' := congrArg p h
    rw [proj, proj] at h'
    change q = r at h'
    subst r
    exact Prod.ext rfl (hi (add_left_cancel h))
  have surj : Surjective f := by
    intro x
    have : p (x - s (p x)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨k,hk⟩ := (he _).mp this
    exact ⟨(p x,k), by simp [f, hk]⟩
  let e := (Equiv.ofBijective f ⟨inj, surj⟩).symm
  have proj' x : (e x).1 = p x := by
    rw [← proj]
    exact congrArg p (e.symm_apply_apply x)
  exact ⟨e, proj', fun _ _ => rfl⟩

end SectionChart
end OAI.NumberTheory.Transcendence.PeriodBounds
