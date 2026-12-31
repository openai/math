module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

/-- A mark over exactly the basic locus, presented by the perfect
quotient ring of that closed locus. -/
structure Swatch (x : S.atlas ⊤ A) (i : R.I) where
  T : R.Alg
  [perfect : PerfectRing T R.p]
  π : A ⟶ T
  surj : Function.Surjective π
  g : R.RatGauge T
  mark : S.Mark ((S.atlas ⊤).map π x) i g
  sharp {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) :
    S.Markable ((S.atlas ⊤).map f x) i → ∃ h, π ≫ h = f

attribute [instance] Swatch.perfect

/-- The chart lies faithfully flat over an affine perfect representing ring. -/
def CoversRaw (x : S.atlas ⊤ A) : Prop :=
  ∃ (C : R.Alg) (_ : PerfectRing C R.p) (u : S.atlas ⊤ C) (f : C ⟶ A),
    (∀ B, Function.Bijective fun g : C ⟶ B => (S.atlas ⊤).map g u) ∧
    f.hom.toRingHom.Flat ∧ Function.Surjective (primeMap f) ∧
    (S.atlas ⊤).map f u = x

/-- A faithfully flat perfect affine chart of the full raw space,
with markings in each slot over the basic locus in this chart. -/
structure SetFlat (S : Shape R) where
  H : R.Alg
  [perfect : PerfectRing H R.p]
  x : S.atlas ⊤ H
  cover : CoversRaw x
  dye : ∀ i, Swatch x i

attribute [instance] SetFlat.perfect

namespace Swatch

variable {x : S.atlas ⊤ A} {i : R.I} (s : Swatch x i) [PerfectRing B R.p]

def val (f : A ⟶ B) (h : S.Markable ((S.atlas ⊤).map f x) i) : R.RatGauge B :=
  R.ratMap (s.sharp f h).choose s.g

lemma val_lift {f : A ⟶ B} (h) (g : s.T ⟶ B) (e : s.π ≫ g = f) :
    s.val f h = R.ratMap g s.g := by
  suffices (s.sharp f h).choose = g from congrArg (fun t => R.ratMap t s.g) this
  ext b
  obtain ⟨b,rfl⟩ := s.surj b
  exact congrArg (fun t => t.hom b) ((s.sharp f h).choose_spec.trans e.symm)

end Swatch

def SetFlat.inspector (b : SetFlat S) : Inspector S b.H where
  x := b.x
  marker f i h := (b.dye i).val f h
  mark f i h := by
    obtain ⟨g,rfl⟩ := (b.dye i).sharp f h
    rw [Swatch.val_lift _ _ g rfl, Space.map_comp]
    exact (b.dye i).mark.map _
  natural f g k e i h h' := by
    obtain ⟨u,rfl⟩ := (b.dye i).sharp f h
    rw [Swatch.val_lift _ _ u rfl, Swatch.val_lift _ _ (u ≫ g) (by rwa [← Category.assoc]),
      Ground.ratMap_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
