module

public import OAI.NumberTheory.Transcendence.Geo.Log.TheoryPairing
public import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagramPairing

/-!
# Pairings on subtheories
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSpace

variable {i j k i' j' k' : ℤ}

namespace SheafTheory.Pairing

variable {S T U : SheafTheory} (p : S.Pairing T U)

def MapsTo (F : S.Subtheory) (G : T.Subtheory) (H : U.Subtheory) : Prop :=
  p.data.MapsTo F.sub G.sub H.sub

variable {F F' : S.Subtheory} {G G' : T.Subtheory} {H H' : U.Subtheory}

def restrict (h : p.MapsTo F G H) : F.sh.Pairing G.sh H.sh where
  data := p.data.restrict h
  bilinear {A K} _ s := by
    let := S.scalar s
    let := T.scalar s
    let := U.scalar s
    have : (F.sub A).Stable K := F.stable s
    have : (G.sub A).Stable K := G.stable s
    have : (H.sub A).Stable K := H.stable s
    have hb : (p.data.app A).Bilinear K := p.bilinear s
    exact hb.restrict (h A)

lemma maps_restrict (h : p.MapsTo F G H) :
    (p.restrict h).Maps p F.ι G.ι H.ι :=
  p.data.maps_restrict h

lemma maps_inclusion (h : p.MapsTo F G H) (h' : p.MapsTo F' G' H')
    (a : F ≤ F') (b : G ≤ G') (c : H ≤ H') :
    (p.restrict h).Maps (p.restrict h') (Subtheory.inclusion a)
      (Subtheory.inclusion b) (Subtheory.inclusion c) :=
  fun _ _ _ _ _ _ _ _ => rfl

lemma mapsTo_cut (h : k ≤ i+j) :
    p.MapsTo (S.cut i) (T.cut j) (U.cut k) :=
  Coeffs.cut.pairing p.data h

end SheafTheory.Pairing

lemma wedge_formDegree (i j : ℤ) :
    wedge.MapsTo (formDegree i) (formDegree j) (formDegree (i+j)) :=
  wedge.mapsTo_cut le_rfl

def wedgeF (i j : ℤ) :
    (formDegree i).sh.Pairing (formDegree j).sh (formDegree (i+j)).sh :=
  wedge.restrict (wedge_formDegree i j)

attribute [local irreducible]
  SheafTheory.global SheafTheory.Hom.global SheafTheory.Pairing.global
  SheafTheory.hyper SheafTheory.Hom.hyper SheafTheory.Pairing.hyper
  SheafTheory.into

def cupF (i j : ℤ) :
    TheoryPairing (derivedF i) (derivedF j) (derivedF (i+j)) :=
  (wedgeF i j).hyper

lemma cupF_inc (i j : ℤ) :
    (cupF i j).Maps cup (incF i) (incF j) (incF (i+j)) :=
  (wedge.maps_restrict (wedge_formDegree i j)).hyper

lemma cupF_le (hi : i' ≤ i) (hj : j' ≤ j) :
    (cupF i j).Maps (cupF i' j') (leF hi) (leF hj)
      (leF (add_le_add hi hj)) :=
  (wedge.maps_inclusion (wedge_formDegree i j) (wedge_formDegree i' j')
    (formDegree_antitone hi) (formDegree_antitone hj)
    (formDegree_antitone (add_le_add hi hj))).hyper

def sectionCupF (i j : ℤ) :
    TheoryPairing (sectionsF i) (sectionsF j) (sectionsF (i+j)) :=
  (wedgeF i j).global

lemma sectionCupF_inc (i j : ℤ) :
    (sectionCupF i j).Maps sectionCup (incΓF i) (incΓF j) (incΓF (i+j)) :=
  (wedge.maps_restrict (wedge_formDegree i j)).global

lemma sectionCupF_le (hi : i' ≤ i) (hj : j' ≤ j) :
    (sectionCupF i j).Maps (sectionCupF i' j') (leΓF hi) (leΓF hj)
      (leΓF (add_le_add hi hj)) :=
  (wedge.maps_inclusion (wedge_formDegree i j) (wedge_formDegree i' j')
    (formDegree_antitone hi) (formDegree_antitone hj)
    (formDegree_antitone (add_le_add hi hj))).global

lemma cupF_into (i j : ℤ) :
    (sectionCupF i j).Maps (cupF i j) (intoF i) (intoF j) (intoF (i+j)) :=
  (wedgeF i j).into

end OAI.NumberTheory.Transcendence.DiffSpace
