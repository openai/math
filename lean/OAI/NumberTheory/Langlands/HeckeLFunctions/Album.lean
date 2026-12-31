module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.Harmonic.WeightPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull

/-!
# Sites and lift comparisons on powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open CategoryTheory FundamentalCurve Sites Forms Lift

variable {k : Type} [Field k] [Points k] {G : Ground}

/-- Input for cohomology on powers. Instantiated on frame powers via
`Game.CurveLeaves.album`. -/
structure Album (k : Type) [Field k] [Points k] (G : Ground) (H : Harmonic G.K) where
  D : Permission G.Z → Display k
  site (P) : IsSite (D P)
  shift {P Q} (f : P ⟶ Q) : DisplayMap (D P) (D Q)
  shift_id (P) : shift (𝟙 P) = DisplayMap.id _
  shift_comp {P Q R} (f : P ⟶ Q) (g : Q ⟶ R) :
    shift (f ≫ g) = (shift f).comp (shift g)
  X (P) : (D P).Test
  U (P) : Setup (D P) (P.Dvs G.Pt)
  good (P) : (U P).Good
  leaf (P) : (U P).Leaf (Legs P.n H)
  ready (P) : (leaf P).Ready (X P)
  move {P Q} (f : P ⟶ Q) : (U Q).Compare (U P) (shift f) (G.divPull f)
  transport {P Q} (f : P ⟶ Q) :
    (leaf Q).Transports (leaf P) (move f) ((H.pullLegs f.sub).restrictScalars ℝ)

attribute [instance] Album.site Album.good

namespace Album

variable {H : Harmonic G.K} (A : Album k G H)
  {P Q R S : Permission G.Z}

/-- Morphism over a substitution, retaining only the map on base rings.
All coefficients considered on the album will be functorial in this data.
This helps particularly with coherence on action quotients. -/
@[ext]
structure Hop (X : (A.D P).Test) (Y : (A.D Q).Test) where
  f : P ⟶ Q
  b : X.base ⟶ Y.base
  lift : ∃ u : (A.shift f).obj X ⟶ Y, baseMap u = b

namespace Hop

variable {A} {X : (A.D P).Test} {Y : (A.D Q).Test}
  {Z : (A.D R).Test} {W : (A.D S).Test}

def up {X' : (A.D P).Test} (u : X ⟶ X') : A.Hop X X' where
  f := 𝟙 P
  b := baseMap u
  lift := by rw [A.shift_id]; exact ⟨u,rfl⟩

def across (f : P ⟶ Q) (X : (A.D P).Test) : A.Hop X ((A.shift f).obj X) where
  f := f
  b := 𝟙 _
  lift := ⟨𝟙 _,baseMap_id _⟩

def thenDo (i : A.Hop X Y) (j : A.Hop Y Z) : A.Hop X Z where
  f := i.f ≫ j.f
  b := i.b ≫ j.b
  lift := by
    rw [A.shift_comp]
    obtain ⟨u,hu⟩ := i.lift
    obtain ⟨v,hv⟩ := j.lift
    refine ⟨(A.shift j.f).map u ≫ v,?_⟩
    erw [baseMap_comp,(A.shift j.f).base_map,hu,hv]

lemma assoc (i : A.Hop X Y) (j : A.Hop Y Z) (k : A.Hop Z W) :
    (i.thenDo j).thenDo k = i.thenDo (j.thenDo k) :=
  Hop.ext (Category.assoc ..) (Category.assoc ..)

lemma id_thenDo (i : A.Hop X Y) : (up (𝟙 X)).thenDo i = i :=
  Hop.ext (Category.id_comp _) (by
    change baseMap (𝟙 X) ≫ i.b = i.b
    rw [baseMap_id,Category.id_comp])

lemma up_comp {X' X'' : (A.D P).Test} (u : X ⟶ X') (v : X' ⟶ X'') :
    up (u ≫ v) = (up u).thenDo (up v) :=
  Hop.ext (Category.id_comp _).symm (baseMap_comp ..)

lemma natural (f : P ⟶ Q) {X' : (A.D P).Test} (u : X ⟶ X') :
    (up u).thenDo (across f X') = (across f X).thenDo (up ((A.shift f).map u)) :=
  Hop.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (((Category.id_comp _).trans ((A.shift f).base_map u))).symm)

lemma factor (i : A.Hop X Y) :
    ∃ u : (A.shift i.f).obj X ⟶ Y, i = (across i.f X).thenDo (up u) :=
  let ⟨u,h⟩ := i.lift
  ⟨u,(Hop.ext (Category.comp_id i.f) ((Category.id_comp _).trans h)).symm⟩

end Hop
end Album
end OAI.NumberTheory.Langlands.HeckeLFunctions
