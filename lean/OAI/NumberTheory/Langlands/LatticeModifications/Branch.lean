module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction

/-!
# Marking branches

(P4) Core spaces for Lang marking/calibration.

An atlas point: lattice `L`, path from `FL`, clutch `b` at `L` to precision `l`.
A marked point: a path from `FX` to `X` in a bounded piece.
A branch links these by a marking `x` taking `L` to `X`, taken
to precision `t` at the standard lattice (on the marked side).

Our spaces are defined without explicit bound parameter: restrict by
pullback over `marked`. For good behavior on a piece of radius `a` see
`MarkRange`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)}
variable {a : ℕ} {t t' t'' l l' l'' : ℕ∞} {Y : Space k}

variable (w a t l) in
/-- A safe range of precisions for marking geometry. -/
structure MarkRange : Prop where
  path : (↑(2 * (a + w.length) + 1 : ℕ) : ℕ∞) ≤ t
  clutch : t + a + a ≤ l

namespace uBranch

variable (p k σ w t l) in
abbrev dataSpace : Space k :=
  uAtlas p k σ w l ×ₛ marked p k σ w ×ₛ isoJet p k n E t

/-- Defining relation on perfect rings, generating the marking space.
Here point equalities involving isoJets serve also as congruences. -/
def exhibited [PerfectRing A p] (d : dataSpace p k σ w t l A) : Prop :=
  ∃ (L : Lats p n E A) (x b : Gauge n E (Ghost p A)),
    let fx := Gauge.shiftMap σ (Ghost.map (pfrob A p)) x
    d.1.clutch = isoJet.pt l L b ∧
    d.2.2 = isoJet.pt t (Lats.std p n E A) x⁻¹ ∧
    d.2.2 = isoJet.pt t (Lats.std p n E A) (fx * b)⁻¹ ∧
    d.2.1.val = (chain.ghostAc ..).act (ghostGauge.pt fx) d.1.path ∧
    d.2.1.val.tgt = (L.gauge x).pt

variable (p k σ w t l) in
def locus : Subsp (dataSpace p k σ w t l) :=
  perfectGen p exhibited

end uBranch

variable (p k σ w t l) in
/-- Universal marking space. -/
def uBranch : Space k := (uBranch.locus p k σ w t l).space


namespace uBranch

section

variable (p k σ w t l)

def atlas : uBranch p k σ w t l ⟶ uAtlas p k σ w l :=
  (locus ..).ι ≫ Space.prod.fst

def result : uBranch p k σ w t l ⟶ marked p k σ w :=
  (locus ..).ι ≫ Space.prod.snd ≫ Space.prod.fst

/-- Inverse gauge fragment at the standard lattice. -/
def key : uBranch p k σ w t l ⟶ isoJet p k n E t :=
  (locus ..).ι ≫ Space.prod.snd ≫ Space.prod.snd

end

lemma ext {x y : uBranch p k σ w t l A} (ha : (atlas ..).app x = (atlas ..).app y)
    (hr : (result ..).app x = (result ..).app y)
    (hk : (key ..).app x = (key ..).app y) : x = y :=
  Subtype.ext (Prod.ext ha (Prod.ext hr hk))

lemma hom_ext {f g : Y ⟶ uBranch p k σ w t l}
    (ha : f ≫ atlas .. = g ≫ atlas ..) (hr : f ≫ result .. = g ≫ result ..)
    (hk : f ≫ key .. = g ≫ key ..) : f = g :=
  Space.hom_ext fun _ x => ext (congrArg (·.app x) ha)
    (congrArg (·.app x) hr) (congrArg (·.app x) hk)

/-- Map in by specifying data. -/
def lift (x : Y ⟶ uAtlas p k σ w l) (y : Y ⟶ marked p k σ w)
    (z : Y ⟶ isoJet p k n E t)
    (h : ∀ {A} (d : Y A), (locus ..).mem (x.app d, y.app d, z.app d)) :
    Y ⟶ uBranch p k σ w t l :=
  (locus ..).lift (Space.prod.lift x (Space.prod.lift y z)) h

section

variable (x : Y ⟶ uAtlas p k σ w l) (y : Y ⟶ marked p k σ w)
    (z : Y ⟶ isoJet p k n E t)

@[reassoc (attr := simp)] lemma lift_atlas (h) : lift x y z h ≫ atlas .. = x := rfl
@[reassoc (attr := simp)] lemma lift_result (h) : lift x y z h ≫ result .. = y := rfl
@[reassoc (attr := simp)] lemma lift_key (h) : lift x y z h ≫ key .. = z := rfl

end

def lowerData (ht : t' ≤ t) (hl : l' ≤ l) :
    dataSpace p k σ w t l ⟶ dataSpace p k σ w t' l' :=
  Space.prod.map (returnLeg.lower _ _ _ hl) (Space.prod.map (𝟙 _) (isoJet.lower ht))

lemma lower_le (ht : t' ≤ t) (hl : l' ≤ l) :
    locus p k σ w t l ≤ (locus ..).preimage (lowerData ht hl) := by
  refine perfectGen_le p _ ((perfectGen_saturated _ _).preimage _) ?_
  rintro B _ d ⟨L,x,b,e,k1,k2,r,tgt⟩
  refine perfectGen_mem p exhibited ⟨L,x,b, ?_, ?_, ?_, r,tgt⟩
  · change (isoJet.lower hl).app d.1.clutch = _
    rw [e, isoJet.lower_pt]
  · change (isoJet.lower ht).app d.2.2 = _
    rw [k1, isoJet.lower_pt]
  · change (isoJet.lower ht).app d.2.2 = _
    rw [k2, isoJet.lower_pt]

variable (p k σ w) in
def lower (ht : t' ≤ t) (hl : l' ≤ l) :
    uBranch p k σ w t l ⟶ uBranch p k σ w t' l' :=
  lift (atlas .. ≫ returnLeg.lower _ _ _ hl) (result ..) (key .. ≫ isoJet.lower ht)
    (fun d => lower_le ht hl d.property)

@[reassoc (attr := simp)]
lemma lower_atlas (ht : t' ≤ t) (hl : l' ≤ l) :
    lower p k σ w ht hl ≫ atlas .. = atlas .. ≫ returnLeg.lower _ _ _ hl := rfl

@[reassoc (attr := simp)]
lemma lower_key (ht : t' ≤ t) (hl : l' ≤ l) :
    lower p k σ w ht hl ≫ key .. = key .. ≫ isoJet.lower ht := rfl

@[reassoc (attr := simp)]
lemma lower_result (ht : t' ≤ t) (hl : l' ≤ l) :
    lower p k σ w ht hl ≫ result .. = result .. := rfl

@[simp] lemma lower_refl : lower p k σ w (le_refl t) (le_refl l) = 𝟙 _ :=
  hom_ext (by simp) (by simp) (by simp)

@[reassoc (attr := simp)]
lemma lower_lower (ht : t' ≤ t) (hl : l' ≤ l) (ht' : t'' ≤ t') (hl' : l'' ≤ l') :
    lower p k σ w ht hl ≫ lower p k σ w ht' hl' = lower p k σ w (ht'.trans ht) (hl'.trans hl) :=
  hom_ext (by simp) (by simp) (by simp)

end uBranch

/-- Map lands in bounded piece. -/
def marked.MapsBounded (f : Y ⟶ marked p k σ w) (a : ℕ) : Prop :=
  ∀ ⦃A⦄ (y : Y A), (marked.piece p k σ w a).mem (f.app y)

variable (t l)

namespace uBranch

/-- Universal marking branch over a given marked piece (or map). -/
abbrev over (f : Y ⟶ marked p k σ w) : Space k :=
  pb (result p k σ w t l) f

/-- Map to the atlas, forgetting markers. -/
abbrev project (f : Y ⟶ marked p k σ w) :
    over t l f ⟶ uAtlas p k σ w l :=
  pb.fst .. ≫ atlas ..

variable (p k σ w a) in
abbrev piece : Space k :=
  over t l (marked.piece p k σ w a).ι

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications
