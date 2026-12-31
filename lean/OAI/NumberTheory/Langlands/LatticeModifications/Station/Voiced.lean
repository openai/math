module
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake

/-! # A voiced pose -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} (r : Station I l y) (A : Badges)
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  (D : ∀ i, Vox R p (C i))

structure Voiced (i : I) (z : r.poses A i) : Prop where
  inside : z.Inside r.x (r.micro i) A
  taut (b : A) (j) : ((D i).vibe (r.joints A i z b j)).Taut (r.x b)

def Articulate (U : UFrame I) : Prop :=
  ∀ n, ∀ᶠ i in U.f, ∀ z, r.Allows A n i z → r.Voiced A D i z

variable {r A D}
lemma Voiced.studio {i} {z} (h : r.Voiced A D i z)
    {T : Take} (sub : T.badges ⊆ A)
    {m} (mu : T.Uniform (r.lens i) m) :
    (T.stock r.x m).Taut (D i)
      (T.songs r.x m (r.s i) z (fun _ hb => Finset.mem_image_of_mem _ (sub hb))) := by
  rintro ⟨b,j⟩
  cases mu b b.prop
  exact h.taut ⟨b,sub b.prop⟩ _

end OAI.NumberTheory.Langlands.LatticeModifications.Station
