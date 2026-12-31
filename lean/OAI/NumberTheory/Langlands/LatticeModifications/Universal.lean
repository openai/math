module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob

/-!
# Returns in a universal lattice context

`returnLeg w l i o` is an atlas with input lattice `i`, with the last lattice
framed w.r.t. `o`. The universal returned atlas uses a variable lattice
`o` with `i = F o`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {T X : Space k} (w : List (Step n E)) (l : ℕ∞)
    (i o : T ⟶ latSpace p k n E) {A B : CommAlgCat.{0} k}

variable (A) in
/-- Point of the relative atlas. -/
@[ext (iff := false)]
structure returnLeg.Point where
  base : T A
  path : chain p k w A
  clutch : isoJet p k n E l A
  src : path.src = i.app base
  start : (isoJet.src ..).app clutch = o.app base
  finish : (isoJet.tgt ..).app clutch = path.tgt

/-- Single return leg. -/
def returnLeg : Space k where
  obj := returnLeg.Point w l i o
  map φ x :=
    { base := T.map φ x.base
      path := (chain ..).map φ x.path
      clutch := (isoJet ..).map φ x.clutch
      src := by rw [Hom.naturality, chain.map_src, x.src]
      start := by rw [Hom.naturality, Hom.naturality, x.start]
      finish := by rw [Hom.naturality, chain.map_tgt, x.finish] }

  map_id x := returnLeg.Point.ext (T.map_id x.base) ((chain p k w).map_id x.path)
    ((isoJet p k n E l).map_id x.clutch)
  map_comp φ ψ x := returnLeg.Point.ext (T.map_comp φ ψ x.base)
    ((chain p k w).map_comp φ ψ x.path) ((isoJet p k n E l).map_comp φ ψ x.clutch)

namespace returnLeg

@[simps] def base : returnLeg w l i o ⟶ T where
  app := Point.base
  naturality _ _ := rfl

@[simps] def path : returnLeg w l i o ⟶ chain p k w where
  app := Point.path
  naturality _ _ := rfl

@[simps] def clutch : returnLeg w l i o ⟶ isoJet p k n E l where
  app := Point.clutch
  naturality _ _ := rfl

variable {w l i o}

@[reassoc (attr := simp)]
lemma src : path w l i o ≫ chain.src .. = base .. ≫ i :=
  Space.hom_ext fun _ x => x.src

@[reassoc (attr := simp)]
lemma start : clutch w l i o ≫ isoJet.src .. = base .. ≫ o :=
  Space.hom_ext fun _ x => x.start

@[reassoc (attr := simp)]
lemma finish : clutch w l i o ≫ isoJet.tgt .. = path .. ≫ chain.tgt .. :=
  Space.hom_ext fun _ x => x.finish

lemma ext {x y : returnLeg w l i o A} (hb : x.base = y.base)
    (hp : x.path = y.path) (hc : x.clutch = y.clutch) : x = y :=
  Point.ext hb hp hc

@[simp] lemma map_base (φ : A ⟶ B) (x : returnLeg w l i o A) :
    ((returnLeg ..).map φ x).base = T.map φ x.base := rfl

@[simp] lemma map_path (φ : A ⟶ B) (x : returnLeg w l i o A) :
    ((returnLeg ..).map φ x).path = (chain p k w).map φ x.path := rfl

@[simp] lemma map_clutch (φ : A ⟶ B) (x : returnLeg w l i o A) :
    ((returnLeg ..).map φ x).clutch = (isoJet p k n E l).map φ x.clutch := rfl


lemma hom_ext {f g : X ⟶ returnLeg w l i o}
    (hb : f ≫ base .. = g ≫ base ..)
    (hp : f ≫ path .. = g ≫ path ..)
    (hc : f ≫ clutch .. = g ≫ clutch ..) : f = g :=
  Space.hom_ext fun _ x => ext (congrArg (·.app x) hb)
    (congrArg (·.app x) hp) (congrArg (·.app x) hc)

section
variable (b : X ⟶ T) (d : X ⟶ chain p k w) (c : X ⟶ isoJet p k n E l)
  (hd : d ≫ chain.src .. = b ≫ i) (hs : c ≫ isoJet.src .. = b ≫ o)
  (ht : c ≫ isoJet.tgt .. = d ≫ chain.tgt ..)
include hd hs ht

@[simps]
def lift : X ⟶ returnLeg w l i o where
  app x := ⟨b.app x,d.app x,c.app x,congrArg (·.app x) hd,
    congrArg (·.app x) hs, congrArg (·.app x) ht⟩
  naturality _ _ := ext (b.naturality ..) (d.naturality ..) (c.naturality ..)

@[reassoc (attr := simp)]
lemma lift_base : lift b d c hd hs ht ≫ base .. = b := rfl

@[reassoc (attr := simp)]
lemma lift_path : lift b d c hd hs ht ≫ path .. = d := rfl

@[reassoc (attr := simp)]
lemma lift_clutch : lift b d c hd hs ht ≫ clutch .. = c := rfl

end

variable (w i o) {l' l'' : ℕ∞}

def lower (h : l' ≤ l) : returnLeg w l i o ⟶ returnLeg w l' i o :=
  lift (base ..) (path ..) (clutch .. ≫ isoJet.lower h) src
    (by simp) (by simp)


@[reassoc (attr := simp)]
lemma lower_base (h : l' ≤ l) :
    lower w i o h ≫ base .. = base .. := rfl

@[reassoc (attr := simp)]
lemma lower_path (h : l' ≤ l) :
    lower w i o h ≫ path .. = path .. := rfl

@[reassoc (attr := simp)]
lemma lower_clutch (h : l' ≤ l) :
    lower w i o h ≫ clutch .. = clutch .. ≫ isoJet.lower h := rfl

@[simp] lemma lower_refl : lower w i o le_rfl = 𝟙 (returnLeg w l i o) := by
  apply hom_ext <;> simp

@[reassoc (attr := simp)]
lemma lower_lower (h : l' ≤ l) (h' : l'' ≤ l') :
    lower w i o h ≫ lower w i o h' = lower w i o (h'.trans h) := by
  apply hom_ext <;> simp

end returnLeg

/-- Universal returned atlas (variable lattice and its Frobenius).
Its projection to `latSpace` is `returnLeg.base`. -/
abbrev uAtlas (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    (σ : E ≃ E) (w : List (Step n E)) (l : ℕ∞) : Space k :=
  returnLeg w l (latSpace.F p k n 1 σ) (𝟙 _)

end OAI.NumberTheory.Langlands.LatticeModifications
