module
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ValuationFrame
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.RingHom.Surjective

/-!
# Explicit pushout API

Some utilities with ring homomorphisms displayed, wrapping Mathlib.
Conventions for `RingPushout t l r b`: top left right bottom;
most base-change lemmas transport along the left side (from top to bottom);
`swap` to transpose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.RingPushout

open CategoryTheory Limits Function
universe u

variable {A B C D E F : Type u} [CommRing A] [CommRing B] [CommRing C]
  [CommRing D] [CommRing E] [CommRing F]
  {t : A →+* B} {l : A →+* C} {r : B →+* D} {b : C →+* D}
  (h : RingPushout t l r b)

include h

lemma swap : RingPushout l t b r := h.flip

lemma apply (x : A) : r (t x) = b (l x) := RingHom.congr_fun h.eq x

lemma liftExists (f : B →+* E) (g : C →+* E) (e : f.comp t = g.comp l) :
    ∃ u : D →+* E, u.comp r = f ∧ u.comp b = g := by
  obtain ⟨u,r',b'⟩ := h.exists_desc (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (CommRingCat.hom_ext e)
  exact ⟨u.hom, congrArg CommRingCat.Hom.hom r', congrArg CommRingCat.Hom.hom b'⟩

lemma uniq {u v : D →+* E} (hr : u.comp r = v.comp r) (hb : u.comp b = v.comp b) :
    u = v :=
  congrArg CommRingCat.Hom.hom (h.hom_ext (k := CommRingCat.ofHom u)
    (CommRingCat.hom_ext hr) (CommRingCat.hom_ext hb))

omit h in
lemma make (e : r.comp t = b.comp l)
    (ext : ∀ {E : Type u} [CommRing E] {u v : D →+* E},
      u.comp r = v.comp r → u.comp b = v.comp b → u = v)
    (lift : ∀ {E : Type u} [CommRing E] (f : B →+* E) (g : C →+* E),
      f.comp t = g.comp l → ∃ u : D →+* E, u.comp r = f ∧ u.comp b = g) :
    RingPushout t l r b := by
  refine IsPushout.mk' (CommRingCat.hom_ext e) ?_ ?_

  · intro E u v hr hb
    exact CommRingCat.hom_ext (ext (congrArg CommRingCat.Hom.hom hr)
      (congrArg CommRingCat.Hom.hom hb))
  · intro E f g w
    obtain ⟨u,hr,hb⟩ := lift f.hom g.hom (congrArg CommRingCat.Hom.hom w)
    exact ⟨CommRingCat.ofHom u,CommRingCat.hom_ext hr, CommRingCat.hom_ext hb⟩

lemma glue {t' : B →+* E} {r' : E →+* F} {b' : D →+* F}
    (k : RingPushout t' r r' b') :
    RingPushout (t'.comp t) l r' (b'.comp b) :=
  h.paste_horiz k

lemma unglue {t' : B →+* E} {r' : E →+* F} {b' : D →+* F}
    (k : RingPushout (t'.comp t) l r' (b'.comp b)) (e : r'.comp t' = b'.comp r) :
    RingPushout t' r r' b' :=
  IsPushout.of_left k (CommRingCat.hom_ext e) h

lemma stack {l' : C →+* E} {r' : D →+* F} {b' : E →+* F}
    (k : RingPushout b l' r' b') :
    RingPushout t (l'.comp l) (r'.comp r) b' :=
  (h.swap.glue k.swap).swap

lemma unstack {l' : C →+* E} {r' : D →+* F} {b' : E →+* F}
    (k : RingPushout t (l'.comp l) (r'.comp r) b') (e : r'.comp b = b'.comp l') :
    RingPushout b l' r' b' :=
  (h.swap.unglue k.swap e.symm).swap

lemma of_bijective_r (g : D →+* E) (hg : Bijective g) :
    RingPushout t l (g.comp r) (g.comp b) := by
  let e := (RingEquiv.ofBijective g hg).toCommRingCatIso
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl)
    (by rw [Iso.refl_hom, Category.id_comp]; rfl)

lemma bijective_lift {r' : B →+* E} {b' : C →+* E} (k : RingPushout t l r' b')
    {g : D →+* E} (hr : g.comp r = r') (hb : g.comp b = b') : Bijective g := by
  obtain ⟨u,ur,ub⟩ := k.liftExists r b h.eq
  have h₁ : u.comp g = .id D :=
    h.uniq (by rw [RingHom.comp_assoc,hr,ur,RingHom.id_comp])
      (by rw [RingHom.comp_assoc,hb,ub,RingHom.id_comp])
  have h₂ : g.comp u = .id E :=
    k.uniq (by rw [RingHom.comp_assoc,ur,hr,RingHom.id_comp])
      (by rw [RingHom.comp_assoc,ub,hb,RingHom.id_comp])
  exact bijective_iff_has_inverse.mpr
    ⟨u,RingHom.congr_fun h₁,RingHom.congr_fun h₂⟩

lemma stable {P : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hp : RingHom.IsStableUnderBaseChange @P) (ht : P t) : P b :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr hp).1 h.flip ht

lemma flat (ht : t.Flat) : b.Flat :=
  h.stable RingHom.Flat.isStableUnderBaseChange ht

lemma finite (ht : t.Finite) : b.Finite :=
  h.stable RingHom.finite_isStableUnderBaseChange ht

lemma finiteType (ht : t.FiniteType) : b.FiniteType :=
  h.stable RingHom.finiteType_isStableUnderBaseChange ht

lemma surjective (ht : Surjective t) : Surjective b :=
  h.stable RingHom.surjective_isStableUnderBaseChange ht

open RingHom

lemma ker_eq (ht : Surjective t) : ker b = (ker t).map l := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
  · let I := (ker t).map l
    let f := Ideal.Quotient.mk I
    have he : ker t ≤ ker (f.comp l) :=
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    obtain ⟨u,_,hu⟩ := h.liftExists (t.liftOfSurjective ht ⟨_,he⟩) f
      (ext (t.liftOfSurjective_comp_apply ht ⟨_,he⟩))
    change _ ≤ I
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f x = 0
    rw [← hu,RingHom.comp_apply, mem_ker.mp hx,map_zero]
  · change b (l x) = 0
    rw [← h.apply, mem_ker.mp hx,map_zero]

lemma bijective (ht : Bijective t) : Bijective b := by
  refine ⟨?_,h.surjective ht.2⟩
  rw [injective_iff_ker_eq_bot, h.ker_eq ht.2, (injective_iff_ker_eq_bot t).mp ht.1, Ideal.map_bot]

omit h

lemma of_ker (e : r.comp t = b.comp l) (ht : Surjective t) (hb : Surjective b)
    (hk : ker b ≤ (ker t).map l) : RingPushout t l r b := by
  refine make e (fun _ he => ext (hb.forall.mpr (RingHom.congr_fun he))) ?_
  intro E _ f g hfg
  have le : ker b ≤ ker g :=
    le_trans hk (Ideal.map_le_iff_le_comap.mpr fun x hx =>
      show g (l x) = 0 from by rw [← RingHom.comp_apply, ← hfg,RingHom.comp_apply,mem_ker.mp hx,map_zero])
  let u := b.liftOfSurjective hb ⟨g, le⟩
  have hul : u.comp b = g := ext (b.liftOfSurjective_comp_apply _ _)
  have sq : (u.comp r).comp t = f.comp t := by
    rw [RingHom.comp_assoc,e,← RingHom.comp_assoc,hul,hfg]
  exact ⟨u,ext (ht.forall.mpr (RingHom.congr_fun sq)),hul⟩

lemma of_bijective (e : r.comp t = b.comp l) (ht : Bijective t) (hb : Bijective b) :
    RingPushout t l r b :=
  of_ker e ht.2 hb.2 (by rw [(injective_iff_ker_eq_bot b).mp hb.1]; exact bot_le)

open scoped TensorProduct

lemma tensor (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] :
    RingPushout (algebraMap A B) (algebraMap A C) (algebraMap B (B ⊗[A] C))
      Algebra.TensorProduct.includeRight.toRingHom :=
  CommRingCat.isPushout_tensorProduct ..

lemma algebra_iff [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D] :
    RingPushout (algebraMap A B) (algebraMap A C) (algebraMap B D) (algebraMap C D) ↔
      Algebra.IsPushout A B C D :=
  CommRingCat.isPushout_iff_isPushout

lemma mount (t : A →+* B) (l : A →+* C) :
    ∃ (D : Type u) (_ : CommRing D) (r : B →+* D) (b : C →+* D), RingPushout t l r b := by
  let := t.toAlgebra
  let := l.toAlgebra
  exact ⟨_,_,_,_,tensor A B C⟩

include h
lemma induction {P : D → Prop} (pure : ∀ x y, P (r x * b y))
    (add : ∀ x y, P x → P y → P (x+y)) (z : D) : P z := by
  let := t.toAlgebra
  let := l.toAlgebra
  obtain ⟨f,fr,fb⟩ := (tensor A B C).liftExists r b h.eq
  obtain ⟨z,rfl⟩ := ((tensor A B C).bijective_lift h fr fb).surjective z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have e : x ⊗ₜ[A] y = algebraMap B (B ⊗[A] C) x * Algebra.TensorProduct.includeRight.toRingHom y := by
      change _ = (x ⊗ₜ[A] 1) * (1 ⊗ₜ[A] y)
      simp
    rw [e,map_mul,← RingHom.comp_apply,fr,← RingHom.comp_apply,fb]
    exact pure ..
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

omit h

lemma of_loc (e : r.comp t = b.comp l) (S : Submonoid A)
    (ht : letI := t.toAlgebra; IsLocalization S B)
    (hb : letI := b.toAlgebra; IsLocalization (S.map l) D) :
    RingPushout t l r b := by
  let := t.toAlgebra
  let := b.toAlgebra
  have : IsLocalization S B := ht
  have : IsLocalization (S.map l) D := hb
  exact (CommRingCat.isPushout_of_isLocalization l r e S).flip

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.RingPushout
