module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album
public import OAI.NumberTheory.Langlands.HOneMap
public import OAI.NumberTheory.Langlands.Hyper.H.Transport

/-!
# Systems with comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

variable {r : Type} [Field r]

/-- System on an album. -/
structure Chord (A : Album k G H) (E : (P : _) → Sys r (A.D P).Test) where
  map {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (i : A.Hop X Y) :
    (E Q).obj Y →ₗ[r] (E P).obj X
  up {P : _} {X X' : (A.D P).Test} (u : X ⟶ X') (x) :
    map (.up u) x = (E P).res u x
  comp {P Q R : _} {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}
    (i : A.Hop X Y) (j : A.Hop Y Z) (x) :
    map i (map j x) = map (i.thenDo j) x

namespace Chord

variable {E : (P : _) → Sys r (A.D P).Test} (c : A.Chord E)

def shift (f : P ⟶ Q) :
    ((E Q).pull (A.shift f).functor).Hom (E P) :=
  .mk (fun X => c.map (.across f X)) (fun u x => by
    change (E P).res u _ = c.map _ ((E Q).res ((A.shift f).map u) x)
    erw [← c.up,← c.up,c.comp,c.comp]
    erw [Hop.natural]
    rfl)

/-- A subsheaf stable on shifts inherits action. -/
lemma stable {S : (P : _) → (X : (A.D P).Test) → Set ((E P).obj X)}
    (h : ∀ {P : _} {X X' : (A.D P).Test} (u : X ⟶ X') {x}, x ∈ S P X' →
      (E P).res u x ∈ S P X)
    (hf : ∀ {P Q : _} (f : P ⟶ Q) X {x}, x ∈ S Q ((A.shift f).obj X) →
      c.map (.across f X) x ∈ S P X)
    (i : A.Hop X Y) {x} (hx : x ∈ S Q Y) :
    c.map i x ∈ S P X := by
  obtain ⟨u,e⟩ := i.factor
  rw [e,← c.comp,c.up]
  exact hf _ _ (h _ hx)

variable {V : (P : _) → Coeff r (A.D P).Test}

/-- Coherence with given cycles. -/
def Fits (c : A.Chord (fun P => (V P).toSys)) (f : P ⟶ Q)
    (m : Cycle ((V Q).pull (A.shift f).functor) (V P) 0) : Prop :=
  ∀ X x, m.app X x = c.map (.across f X) x

private lemma cell {F G : DisplayMap (A.D P) (A.D Q)} (e : F = G) :
    ∃ α : F.functor ⟶ G.functor, ∀ X, baseMap (α.app X) = 𝟙 _ := by
  subst G
  exact ⟨𝟙 _, fun _ => baseMap_id _⟩

variable {c : A.Chord (fun P => (V P).toSys)}

lemma Fits.id
    {m : Cycle ((V P).pull (A.shift (𝟙 P)).functor) (V P) 0}
    (h : c.Fits (𝟙 P) m) (x) :
    Hyper.H.transport (A.shift (𝟙 P)).lifts m x = x := by
  obtain ⟨α,hα⟩ := cell (A.shift_id P).symm
  symm
  refine (Hyper.H.transport_self x).symm.trans
    (Hyper.H.transport_along _ _ _ _ α (fun X y => ?_) x)
  have e : Hop.up (α.app X) = Hop.across (𝟙 P) X := Hop.ext rfl (hα X)
  exact (c.up _ y).symm.trans ((congrArg (fun i => c.map i y) e).trans (h X y).symm)

lemma Fits.comp
    {f : P ⟶ Q} {g : Q ⟶ R}
    {a : Cycle ((V Q).pull (A.shift f).functor) (V P) 0}
    {b : Cycle ((V R).pull (A.shift g).functor) (V Q) 0}
    {m : Cycle ((V R).pull (A.shift (f ≫ g)).functor) (V P) 0}
    (ha : c.Fits f a) (hb : c.Fits g b) (hm : c.Fits (f ≫ g) m) (x) :
    Hyper.H.transport (A.shift (f ≫ g)).lifts m x =
      Hyper.H.transport (A.shift f).lifts a (Hyper.H.transport (A.shift g).lifts b x) := by
  obtain ⟨α,hα⟩ := cell (A.shift_comp f g).symm
  symm
  refine Hyper.H.transport_coherent _ _ _ _ _ _ α (fun X y => ?_) x
  rw [ha,hb,hm]
  have e : (Hop.across f X).thenDo ((Hop.across g _).thenDo (.up (α.app X))) =
      Hop.across (f ≫ g) X :=
    Hop.ext (congrArg (f ≫ ·) (Category.comp_id g))
      ((Category.id_comp _).trans ((Category.id_comp _).trans (hα X)))
  erw [← c.up,c.comp (Hop.across g _),c.comp,e]
  rfl

end Chord
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
