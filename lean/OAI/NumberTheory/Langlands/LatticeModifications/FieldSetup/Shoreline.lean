module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Atlas

/-!
# Plaques in specified gauge sets
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Set

open MGL

variable {F : Type} [Field F] [NumberField F]

/-- Labels admitting a simultaneous gauge with prime components equal to one. -/
def white (S : FieldSetup F) (T : Finset Nat.Primes) : Set (AutoSpace S.n F) :=
  {d | ∃ h, toAuto h = d ∧ ∀ p ∈ T, primePart p h = 1}

/-- Offset-invariant palette of plaque labels. -/
def Tides {n : ℕ} (L : Set (AutoSpace n F)) : Prop :=
  ∀ g : Offset n F, MapsTo ((Offset.adel g)⁻¹ • ·) L L

lemma tides_white (S : FieldSetup F) (T : Finset Nat.Primes) : Tides (S.white T) := by
  rintro g _ ⟨h,rfl,hh⟩
  refine ⟨h * Offset.adel g,toAuto_mul ..,fun p hp => ?_⟩
  rw [map_mul,hh p hp,one_mul]
  exact primePart_ofArch ..

namespace FanMap

variable {S : FieldSetup F} {s t : S.FanMap} {L : Set (AutoSpace S.n F)}

lemma Slides.sweep {g} (h : s.Slides t g) (fix : Tides L) (ht : t.front ⊆ L) :
    s.front ⊆ L := by
  intro d hd
  simpa using fix g⁻¹ (ht (h hd))

lemma front_tides (s : S.FanMap) (fix : Tides L) (hs : ∀ i, s.base i ∈ L) :
    s.front ⊆ L := by
  refine iUnion_subset (fun i => ?_)
  rintro _ ⟨g,-,rfl⟩
  exact fix g (hs i)

lemma clean (s : S.FanMap) (fix : Tides L) (hs : s.front ⊆ L) :
    ∃ t : S.FanMap, t.front = s.front ∧ ∀ i, t.base i ∈ L := by
  classical
  let I := {i : Fin s.n // s.base i ∈ L}
  let e := (Fintype.equivFin I).symm
  let f := Subtype.val ∘ e
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨⟨_, s.base ∘ f, s.mask ∘ f, fun i => s.reads _, fun i j h => s.apart (inj.ne h)⟩,
    ?_, fun i => (e i).property⟩
  apply Subset.antisymm
  · exact iUnion_subset fun i _ h => mem_iUnion.mpr ⟨f i,h⟩
  · intro d hd
    have ok := hs hd
    obtain ⟨i,g,hg,rfl⟩ := mem_iUnion.mp hd
    have hi : s.base i ∈ L := by simpa using fix g⁻¹ ok
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have eq : f j = i := congrArg Subtype.val hj
    refine mem_iUnion.mpr ⟨j,g,?_,?_⟩
    · simpa [eq] using hg
    · simp [eq]

lemma regaugeTube (d : AutoSpace S.n F)
    (k : MGL S.n (Adele F)) (hk : k ∈ S.b)
    (g : Offset S.n F) (h) :
    Offset.tube (k⁻¹ • d) (g,h) = Offset.tube d (g,k*h) := by
  have com : Commute (Offset.adel g) k := commute_ofArch _ (S.b_le hk)
  change (Offset.adel g*h)⁻¹ • k⁻¹ • d = (Offset.adel g*(k*h))⁻¹ • d
  rw [←mul_smul, ←mul_inv_rev, com.left_comm]

/-- Re-mark each sheet by the chosen element of the level. -/
def remarked (s : S.FanMap) (k : Fin s.n → MGL S.n (Adele F))
    (hk : ∀ i, k i ∈ S.b) :
    {t : S.FanMap // t.land = s.land} := by
  let K := S.b
  let b i := (k i)⁻¹ • s.base i
  have read (i) : InjOn (Offset.tube (b i)) (closure (s.mask i : Set _) ×ˢ K) := by
    rintro ⟨g,h⟩ ⟨mg,mh⟩ ⟨x,y⟩ ⟨mx,my⟩ e
    unfold b at e
    rw [regaugeTube _ _ (hk i),regaugeTube _ _ (hk i)] at e
    have := s.reads i (x₁ := (g,k i*h)) (x₂ := (x,k i*y))
      ⟨mg,K.mul_mem (hk i) mh⟩ ⟨mx,K.mul_mem (hk i) my⟩ e
    simpa using this

  have image (i) : Offset.tube (b i) '' ((s.mask i : Set _) ×ˢ K) =
      Offset.tube (s.base i) '' ((s.mask i : Set _) ×ˢ K) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨g,h⟩,⟨mg,mh⟩,rfl⟩
      exact ⟨(g,k i*h),⟨mg,K.mul_mem (hk i) mh⟩,(regaugeTube _ _ (hk i) ..).symm⟩
    · rintro _ ⟨⟨g,h⟩,⟨mg,mh⟩,rfl⟩
      refine ⟨(g,(k i)⁻¹ * h),⟨mg,K.mul_mem (K.inv_mem (hk i)) mh⟩,?_⟩
      unfold b
      rw [regaugeTube _ _ (hk i),mul_inv_cancel_left]
  refine ⟨⟨_, b, s.mask, read, ?_⟩, iUnion_congr image⟩
  intro i j h
  rw [image i,image j]
  exact s.apart h

lemma remarked_base (s : S.FanMap) k hk (i : Fin s.n) :
    (s.remarked k hk).val.base i = (k i)⁻¹ • s.base i := rfl

lemma regauge (s : S.FanMap)
    (all : ∀ d, ∃ k ∈ S.b, k⁻¹ • d ∈ L) :
    ∃ t : S.FanMap, t.land = s.land ∧ ∀ i, t.base i ∈ L := by
  choose k hk ok using fun i => all (s.base i)
  exact ⟨_, (s.remarked k hk).property, ok⟩

end FanMap

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
