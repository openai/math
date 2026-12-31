module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Rational
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Rational Witt frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} (S : Shape R)
  (A : Type) [CommRing A] [ZeroCast A R.p]

abbrev rationalTags (i : R.I) :=
  Tags.rational R.p (S.profile i) R.σ A

def RatStrings := (i : R.I) → (S.rationalTags A i).String
def Score := (i : R.I) → (S.rationalTags A i).Framed

variable {S A}
  {B C : Type} [CommRing B] [ZeroCast B R.p] [CommRing C] [ZeroCast C R.p]

namespace RatStrings

def map (f : A →+* B) (x : S.RatStrings A) : S.RatStrings B :=
  fun i => (x i).map (Tags.rationalHom _ _ _ f)

@[simp] lemma map_id (x : S.RatStrings A) : x.map (.id _) = x :=
  funext fun i => by
    unfold map
    rw [Tags.rationalHom_id, Tags.String.map_id]

lemma map_comp (f : A →+* B) (g : B →+* C) (x : S.RatStrings A) :
    x.map (g.comp f) = (x.map f).map g :=
  funext fun i => by
    unfold map
    rw [Tags.rationalHom_comp, Tags.String.map_comp]

end RatStrings

namespace Score

def data (x : S.Score A) : S.Matrices (WittVector R.p A) := fun i => (x i).data
def close (x : S.Score A) : R.I → Gauge R.n R.E (Laurent R.p A) := fun i => (x i).close
def strings (x : S.Score A) : S.RatStrings A := fun i => (x i).string

@[ext] lemma ext {x y : S.Score A} (h : x.data = y.data) (k : x.close = y.close) :
    x = y :=
  funext fun i => Tags.Framed.ext (congrFun h i) (congrFun k i)

def map (f : A →+* B) (x : S.Score A) : S.Score B :=
  fun i => (x i).map (Tags.rationalHom _ _ _ f)

variable (f : A →+* B) (g : B →+* C) (x : S.Score A)

@[simp] lemma map_id : x.map (.id _) = x :=
  funext fun i => by
    unfold map
    rw [Tags.rationalHom_id, Tags.Framed.map_id]

lemma map_comp : x.map (g.comp f) = (x.map f).map g :=
  funext fun i => by
    unfold map
    rw [Tags.rationalHom_comp, Tags.Framed.map_comp]

lemma data_map : (x.map f).data = Matrices.map (WittVector.map f) x.data := rfl
lemma close_map (i) : (x.map f).close i = Gauge.map (Laurent.map f) (x.close i) := rfl
lemma strings_map : (x.map f).strings = x.strings.map f :=
  funext fun _ => Tags.Framed.map_string ..

lemma strings_surjective : Function.Surjective (strings : S.Score A → _) := by
  intro s
  choose y hy using fun i => Tags.Framed.string_surjective (s i)
  exact ⟨y,funext hy⟩

end Score
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
