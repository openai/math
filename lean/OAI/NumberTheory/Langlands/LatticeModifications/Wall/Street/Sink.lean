module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Core
import OAI.NumberTheory.Langlands.AG.RedCore

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG
variable {R : Roster} {S : Shape R}

variable {A B C : R.Alg} {r : A}

structure Sink (r : A) (f : A ⟶ B) : Prop where
  vanishes : f r = 0
  reflect : ∀ x, f x = 0 → ∃ n : ℕ, r ∣ x^n
  surj : Function.Surjective f.hom

lemma sink (r : A) [PerfectRing A R.p] :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (f : A ⟶ B), Sink r f := by
  let I := (Ideal.span {r}).radical
  let B : R.Alg := .of _ (A ⧸ I)
  let f : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ I)
  have hs : Function.Surjective f.hom := Ideal.Quotient.mk_surjective
  have hr : I.IsRadical := Ideal.radical_isRadical _
  have : ZeroCast B R.p := commAlg_zeroCast _ B
  have test (x) : f x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  refine ⟨B,⟨⟨?_,?_⟩⟩,f, (test _).mpr (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton r))),?_,hs⟩
  · change Function.Injective (pfrob B R.p)
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x
    obtain ⟨x,rfl⟩ := hs x
    intro e
    have : f (x^R.p) = 0 := (map_pow f.hom _ _).trans e
    exact (test _).mpr (hr ⟨_,(test _).mp this⟩)
  · intro x
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := (PerfectRing.bijective_frobenius (p := R.p)).surjective x
    exact ⟨f y,(map_pow f.hom y R.p).symm⟩
  · intro x hx
    obtain ⟨n,h⟩ := (test x).mp hx
    exact ⟨n, Ideal.mem_span_singleton.mp h⟩

lemma Sink.factor {f : A ⟶ B} (h : Sink r f)
    [PerfectRing C R.p] (g : A ⟶ C) (hg : g r = 0) :
    ∃ m, f ≫ m = g := by
  have := isReduced_of_pfrob_bij R.p C
  have k : RingHom.ker f.hom.toRingHom ≤ RingHom.ker g.hom.toRingHom := by
    intro x hx
    obtain ⟨n,hn⟩ := h.reflect x hx
    change g x = 0
    have e : g r ∣ g (x^n) := map_dvd g.hom hn
    rw [hg, zero_dvd_iff] at e
    exact IsNilpotent.eq_zero ⟨n, (map_pow g.hom _ _).symm.trans e⟩
  refine ⟨CommAlgCat.ofHom (f.hom.liftOfSurjective h.surj g.hom k),?_⟩
  ext x
  exact f.hom.liftOfSurjective_apply h.surj _ k x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
