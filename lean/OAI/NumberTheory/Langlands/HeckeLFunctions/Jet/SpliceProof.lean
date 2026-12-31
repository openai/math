module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Splice
public import OAI.NumberTheory.Langlands.ED.Anomaly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.CoatLight
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Quality
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet.Prints
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Charge
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Flash
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Lapse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet.After
import OAI.NumberTheory.Langlands.ED.AnomalyBasic

/-!
# Splicing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Forms

variable [Division] [Division.Laws] [PencilExtension.{0}]

private theorem fixedPad
    {C : Ac.{0}} [Tensor C] {U : Scope C} {R R' : Arith} [R'.Coherent]
    {P : U.Paint R} {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
    {s' : Scalar R'} {T : Target C} {L : TFun R.B R'.B}
    (h : Cabinet P (ink P k₀) s' T L) : FixedPad k₀ P (portrait s' L) := by
  classical
  intro d s hs Y m
  have v := h.valid'
  let A := s.a.A
  let Z := P.F Y
  let E := (A.post (tRight Z)).post L.toAF
  let B := A.post L.toAF
  have post (D : Diagram (Stamp d) R.B) (a : (ink P k₀).Horizontal D) :
      s'.Horizontal (D.post L.toAF) :=
    ⟨a.pencil.post v.effective h.aim, (h.rank _).symm ▸ a.pos⟩
  have a : (ink P k₀).Horizontal A := hs.mount.horiz
  have b : s'.Horizontal B := post A a
  have z : 0 < brank (L Z) := lt_of_lt_of_eq zero_lt_one ((h.store Y).trans m).symm
  have e : s'.Horizontal E := post _ (a.spect h.valid (z.trans_eq (h.rank _)))
  have c : Compares Set.univ (B.post (tRight (L Z))) Set.univ E 1 := by
    refine ⟨fun _ _ => trivial, .trans ?_ Compares.refl.iso⟩
    refine .mk (fun W _ => L.mul (A W) Z) (fun _ _ _ _ f => ?_)
    have t := L.mul_nat (A.map f) (aid Z)
    rw [AF.map_aid] at t
    exact t
  have ba := b.spect v z
  change Plates.mk (gram E) (s'.homega E) = Plates.mk (gram B) (s'.homega B)
  congr 1
  · funext x y
    rw [← b.gram_spect v z, ba.gram_compare v e c, rowAct_one, rowAct_one]
  · funext x y
    rw [← b.homega_spect v z, ba.homega_compare v e c, rowAct_one, rowAct_one]

theorem splice [AnomalyAPI] [Serre.Available.{0}]
    [DeviationAPI] [HavePricing] [Framed.FlatProductLaw] : SpliceAPI where
  flashes {C _ _ _ _ U S R R₁ R₂ R' _ _ _ _ P P₁ P₂ k _ _ k₀ _ _ _ s' L x y}
    l b len_mass ex op op₁ op₂ r := by
    rintro ⟨t,V,eq,sc,x',y'⟩ side
    obtain ⟨F,f,w⟩ := V.lit eq sc l b len_mass (fun h => h)
    have h : Quality k₀ (portrait s' L) x y := quality (b.prints f) ⟨fun a X => S.F.map_tScalar _ _, ex⟩
      (presentsPair op op₁ op₂ r (w x x') (w y y') k₀)
    intro d
    exact flashes (fun Y => (b.wire Y).obj) (fixedPad b)
      (snaps side h (fun _ _ _ _ _ _ => lapse _))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
