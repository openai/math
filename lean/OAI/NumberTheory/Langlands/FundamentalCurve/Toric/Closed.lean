module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.JetMat
public import OAI.NumberTheory.Langlands.OC.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.Valid

/-!
# Dictionary to the closed-endpoint convention

The representative used for the bundle of binary forms also gives
**literal degree** width × scale, via this dictionary. Equates the data
used in the return assertions with ordinary vectors and matrices in
that degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Closed

open ArithmeticIntersections OC
open scoped Ac

variable (s : Scale)

/-- Binary form dual with both endpoints. Coordinate j indexes the
monomial having exponent j on the second variable. -/
abbrev axis (a : ℝ) : Space s where
  grade := 1
  basis i := Fin (wid s i a + 1)
  bound := by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    refine ⟨n + 1, ?_⟩
    filter_upwards [wid_le s hn.le, wid_nat s n] with i h e
    simpa only [Fintype.card_fin, pow_one, add_mul, one_mul]
      using Nat.add_le_add (h.trans e.le) (s.K_pos i)

abbrev wire (a : ℝ) := Wire.leaf (axis s a)

abbrev wire₂ (a b : ℝ) := (wire s a).pair (wire s b)

abbrev F := (⊥ : LField)

/-- Monomial projector. -/
def head (a t : ℝ) : Mat (axis s a) (axis s a) F :=
  fun i => Matrix.diagonal (fun j => if j.val < wid s i t then 1 else 0)

/-- Taylor columns in the chart U₀=1. -/
def jets (a t : ℝ) : Mat (line s t) (axis s a) F :=
  fun _ => ReefDFT.inject _ _ 1 1

/-- Dual multiplication by the Frobenius bracket power. -/
def matrix {R : Type} [CommRing R] (a b : ℝ) (q : ℕ) (t : ℝ) :
    Mat (wire₂ s a b).space (wire₂ s (a-t) (b-q*t)).space R :=
  fun i => cutM ((win _).prodMap (win _)) ((win _).prodMap (win _))
    (br q ^ wid s i t)

variable {s} {B : Base} (r : Realization s B)

/-- Horizontal bundle representative, as in the Return theorem. -/
abbrev E (a : ℝ) := (axes r a).E
abbrev product (a b : ℝ) := (E r a).tensor (E r b)

abbrev chart := ∀ a, IsoA (E r a).obj (r.obj (wire s a)).obj

/-- Local shortening, read in that representative via the bundle chart. -/
def shorten (e : chart r) (v : Place F) (l u a b : ℝ) (q : ℕ) (t : ℝ) :
    Mor ((B.place F v).reduce l u (product r a b).obj)
      ((B.place F v).reduce l u (product r (a-t) (b-q*t)).obj) :=
  ((B.place F v).reduce l u).map ((e a).hom ⊗ₐ (e b).hom) ≫ₐ
  r.win v l u (wire₂ s a b) (wire₂ s _ _) (matrix s a b q t) ≫ₐ
  ((B.place F v).reduce l u).map ((e (a-t)).inv ⊗ₐ (e (b-q*t)).inv)

section Pad

variable {R : Arith} (w : R.Place) (l u : ℝ) (P X Y : R.Bundle)

abbrev pad := (P.tensor X).tensor (P.tensor Y)

/-- Local shortening with two left passive copies; we are free to
choose target representative so don't interchange back. -/
def interleave {Z : R.C} (f : Mor (w.reduce l u (X.tensor Y).obj) Z) :
    Mor (w.reduce l u (pad P X Y).obj) ((P.tensor P).obj ⊗ₒ Z) :=
  (w.reduce l u).map (tInterchange P.obj P.obj X.obj Y.obj).inv ≫ₐ
    (w.rgtComb l u (P.tensor P) (X.tensor Y)).inv ≫ₐ
    aid _ ⊗ₐ f

end Pad

structure Reads (e : chart r) : Prop where
  head_ok (a t) : (head s a t).Admissible
  head_chart (a t) :
    (axes r a).head t = (E r a).map (r.obj (wire s a)) (e a).hom ≫ₐ
      r.map (wire s a) (wire s a) (head s a t) ≫ₐ
      (r.obj (wire s a)).map (E r a) (e a).inv

  jets_ok (a t) : (jets s a t).Admissible
  pkt {a t} : 0 ≤ t → t ≤ a →
    (axes r a).pkt idSite t = (r.map (bin s t) (wire s a) (jets s a t) ≫ₐ
      (r.obj (wire s a)).map (E r a) (e a).inv).range

  integral (v : FinPlace F) (a b q t) :
    (matrix (R := v.Comp) s a b q t).AtMost 0
  br (v : FinPlace F) (l u a b q) {t} : 0 ≤ t →
    (B.place F v.toPlace).canSpec.sp l u (product r a b) (brackets r a b q t) =
      (shorten r e v.toPlace l u a b q t).ker
  passive (P) (v : FinPlace F) (l u a b q) {t} : 0 ≤ t →
    let w := B.place F v.toPlace
    w.canSpec.sp l u (pad P (E r a) (E r b)) ((brackets r).pad P a b q t) =
      (interleave w l u P (E r a) (E r b) (shorten r e v.toPlace l u a b q t)).ker

structure API : Prop where
  degree (s : Scale) (a : ℚ) (ha : 0 ≤ a) : ∀ᶠ i in s.U, (wid s i a : ℝ) = a * s.K i
  window : WinAPI
  reads {s : Scale} {B : Base} [B.Valid] (r : Realization s B) :
    ∃ e : chart r, Reads r e

end Closed
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
