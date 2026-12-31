module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Map

/-!
# Lifting strings using lifts of modifications
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R B S : Type}
  [CommRing A] [CommRing R] [Algebra A R]
  [CommRing B] [CommRing S] [Algebra B S]
  {D : Tags P A R} {D' : Tags P B S}

lemma string_lift (f : Hom D D')
    (inj : Function.Injective (f.coset (m := n) (F := E)))
    (step : ∀ i X Y, (P.step i).Modifies (D'.z i) (f.coset X) Y →
      ∃ Z, f.coset Z = Y ∧ (P.step i).Modifies (D.z i) X Z)
    {x : D'.String} (hx : ∃ X, f.coset X = x.lat (Fin.last _)) :
    ∃ y, String.map f y = x := by
  have lat (j : P.Vertex) : ∃ X, f.coset X = x.lat j := by
    induction j using Fin.induction with
    | zero =>
      obtain ⟨X,hX⟩ := hx
      exact ⟨D.twist X,by rw [f.coset_twist,hX,x.start]⟩
    | succ i ih =>
      obtain ⟨X,hX⟩ := ih
      obtain ⟨Z,hZ,_⟩ := step (.inl i) X (x.lat i.succ) (by rw [hX]; exact x.leg i)
      exact ⟨Z,hZ⟩
  choose y hy using lat
  choose z hz zh using fun i => step (.inr i) (Coset.mk A 1) (x.aux i)
    (by rw [f.coset_one]; exact x.auxMod i)

  refine ⟨⟨y,z,inj ?_,fun i => ?_,zh⟩, String.ext (funext hy) (funext hz)⟩
  · rw [f.coset_twist,hy,hy,x.start]
  · obtain ⟨Z,hZ,h⟩ := step (.inl i) (y i.castSucc) (x.lat i.succ)
      (by rw [hy]; exact x.leg i)
    rwa [inj ((hy _).trans hZ.symm)]

end OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom
