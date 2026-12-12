module

public import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.Transport
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.MarkedPairs
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Paths

/-!
# The calibration

We take the relative homology action via mod m cohomology and the actual
étale paths. This file specifies the calibration precisely.

* Family over the affine base A containing y; one may pull to X.
* Evaluate cohomology on loop and path at each end.
* The two values are preserved when moving those paths by the formulas.
* Thus arithmetic action on the lattice:
  Relative homology has basis loop, path over ℤ and with finite
  coefficients (see also the backing). Take adic columns of their
  coefficients. The action is by reduction at each level, as detected by
  these cohomological pairings. We give a formula over ℤ_p itself
  and prove it uniquely gives the correct action at all finite levels.

Compare in particular IteratedPeriods Iteration (for global frames
see KGlobal), IteratedPeriods, OAI.NumberTheory.Transcendence.MumfordTate.Example, *Schanuel's conjecture* L560ff.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer

open _root_.AlgebraicGeometry Cell Curves Curves.Paths OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer

/-- Y-marking over the geometric point. Normalize the point by going
all the way to the pair over ℂ with second mark the given value. -/
abbrev heading (y : ℂˣ) (c : ℂ) (h : Complex.exp c = y) :
    OAI.NumberTheory.Transcendence.MumfordTate.Example.Choice (.id ℂ) (fun _ : Unit => y) :=
  ⟨fun _ => c, fun _ => h⟩

section Coordinates

variable {A : Type} [CommRing A] {y : Aˣ} {x z : (Sp A).pt ℂ} {a b : ℂ}

/-- Loop/path coordinates for fiber Betti cohomology.
A value of index none pairs with the loop; some () pairs with the path. -/
def face {R : Type} [Ring R] (ha : Log x y a)
    (v : (Global.pair y).HB x R 1) (i : Option Unit) : R :=
  (heading (Global.mark y x.toRingHom) a ha).eval i
    ((Global.step y x.toRingHom).pullB _ _ (by simp [Sp.map_pt]) v)

abbrev sheet (x : (Sp A).pt ℂ) (y : Aˣ) (m : ℕ) :=
  (Global.pair y).relHet (ZMod m) 1 (Arch.toGeomPt x)

/-- Finite-coefficient coordinates on étale cohomology. -/
def spoke {m : ℕ} (ha : Log x y a) (v : sheet x y m) (i : Option Unit) : ZMod m :=
  face ha ((Global.pair y).relEB _ _ x v) i

/-- Action of an affine block on a homology column. -/
def act {R : Type} [CommRing R] (u v : R) (s : R × R) : R × R :=
  (u * s.1 + v * s.2, s.2)

def readColumn {p : ℕ} [Fact p.Prime] (n : ℕ) (s : ℤ_[p] × ℤ_[p])
    (e : Option Unit → ZMod (p ^ n)) : ZMod (p ^ n) :=
  PadicInt.toZModPow n s.1 * e none + PadicInt.toZModPow n s.2 * e (some ())

/-- t reads the transport of s, by the pairing test. -/
def Reads (p : ℕ) [Fact p.Prime] (h : IteratedPeriods.Etale.LisseCohomology (Global.pair y))
    (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z) (s t : ℤ_[p] × ℤ_[p]) : Prop :=
  ∀ (n : ℕ) (v : sheet x y (p ^ n)),
    readColumn n t (spoke hb (h.transportStalk (p ^ n) 1 w v)) = readColumn n s (spoke ha v)

end Coordinates

/-- Transport in the literal basis at all levels. -/
structure Calibration : Prop where
  sound {A : Type} [CommRing A] [Algebra ℚ A] (y : Aˣ) :
    IteratedPeriods.Etale.CompatibleCohomology (Global.pair y)
  face_bijective {A : Type} [CommRing A] {x : (Sp A).pt ℂ} {y : Aˣ} {a : ℂ}
      (ha : Log x y a) (R : Type) [Ring R] :
    Function.Bijective (face (R := R) ha)
  spoke_bijective {A : Type} [CommRing A] {x : (Sp A).pt ℂ} {y : Aˣ} {a : ℂ}
      (ha : Log x y a) (m : ℕ) [NeZero m] :
    Function.Bijective (spoke (m := m) ha)
  reads (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℚ A] [IsDomain A]
      {x z : (Sp A).pt ℂ} {y : Aˣ} {a b : ℂ}
      (ha : Log x y a) (hb : Log z y b) (w : ComplexEtalePath x z)
      (s t : ℤ_[p] × ℤ_[p]) :
    Reads p (sound y).toLisseCohomology ha hb w s t ↔
      t = act (scale p w).val (shift p y a b w) s

end OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer
