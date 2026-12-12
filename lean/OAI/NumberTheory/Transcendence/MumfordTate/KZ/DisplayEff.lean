module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Display
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Eff.Quot
public import OAI.NumberTheory.Transcendence.Eff.Localization
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Effective solution variety
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect.Eqns

open Set Filter Topology


open AlgebraicGeometry CategoryTheory Effective

@[effect] lemma eff_J :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.J) := by
  unfold J
  eff

@[effect] lemma zeroRing :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), enumRing p.ZeroRing) := by
  eff

@[effect] lemma eff_quot :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.quot) := by
  eff_intro n m p
  eff_change getE (Ideal.Quotient.mk (Ideal.span (range p)))
  eff

@[effect] lemma coord :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), enumRing p.Coord) := by
  eff

@[effect] lemma eff_quotLoc :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.quotLoc) := by
  unfold quotLoc
  eff

@[effect] lemma eff_xy :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.x ∧ₑ getE p.y) := by
  unfold x y
  eff

@[effect] lemma base :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE (algebraMap ℚ p.Coord)) := by
  eff

@[effect] lemma eff_inverseJ :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.inverseJ) := by
  eff_intro n m p
  eff_search_eq fun y => p.quotLoc p.J * y = 1
  · exact fun y => ⟨fun h => p.unit_J.mul_left_cancel (h.trans p.mul_inverseJ.symm),
      by rintro rfl; exact p.mul_inverseJ⟩
  · eff
  · eff

@[local effect] lemma finSumEff : Eff (@finSumFinEquiv) := by
  unfold finSumFinEquiv
  eff

@[effect] lemma eff_gen :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.gen) := by
  unfold gen pack
  eff

@[effect] lemma eff_equations :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.equations) := by
  unfold equations slot
  eff

@[effect] lemma eff_display :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), getE p.display) := by
  unfold display
  eff

@[effect] lemma data [ViewAPI] :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m), schemeData p.space) := by
  eff_intro n m p
  eff_change schemeData p.display.spec
  eff

abbrev global {n m : ℕ} (p : Rect.Eqns n m) : p.Coord ≃+* Γ(p.space.X, ⊤) := Sp.global

@[effect] lemma eff_global [ViewAPI] :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m),
      getE p.global) := by
  eff_intro n m p
  eff_change getE p.display.global
  eff

@[effect] lemma eff_zeroLift :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m),
      ALL (A : Type) [CommRing A] [Algebra ℚ A] [ERep A],
      enumRing A ⟶ₑ getE (algebraMap ℚ A) ⟶ₑ
      INPUT (x : Fin n → A) (y : Fin m → A), ALL h : p.Sol x y, getE h.zeroLift) := by
  eff_intro n m p A _ _ _ _ _ x y h
  eff_change getE (Ideal.Quotient.lift (Ideal.span (range p))
    (MvPolynomial.aeval (Sum.elim x y)).toRingHom _)
  eff

@[effect] lemma eff_lift :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m),
      ALL (A : Type) [CommRing A] [Algebra ℚ A] [ERep A],
      enumRing A ⟶ₑ getE (algebraMap ℚ A) ⟶ₑ
      INPUT (x : Fin n → A) (y : Fin m → A), ALL h : p.Sol x y, getE h.lift) := by
  eff_intro n m p A _ _ _ _ _ x y h
  eff_change getE (IsLocalization.Away.lift (S := p.Coord) (p.quot p.J) (g := h.zeroLift.toRingHom) h.2)
  eff_apply LocalizationEff.away_lift p.ZeroRing A h.zeroLift.toRingHom (p.quot p.J) h.2 <;> eff

@[effect] lemma eff_comap :
    Can (INPUT (n m k : ℕ) (p : Rect.Eqns n m) (q : Rect.Eqns k m) (f : PolyMap n k),
      ALL h : p.Maps q f, getE h.comap) := by
  eff_intro n m k p q f h
  eff_change getE (Sol.lift h)
  eff_apply eff_lift k m q p.Coord (f.atX p.x) p.y h
  all_goals try eff_change getE (fun i => MvPolynomial.aeval p.x (f i))
  all_goals eff

@[effect] lemma eff_arrow [ViewAPI] :
    Can (INPUT (n m k : ℕ) (p : Rect.Eqns n m) (q : Rect.Eqns k m) (f : PolyMap n k),
      ALL h : p.Maps q f, getE h.arrow) := by
  eff_intro n m k p q f h
  eff_have : fullMapData p.display.spec q.display.spec (Sp.map h.comap.toRingHom)
  · eff
  eff_change mapData p.display.spec q.display.spec (Sp.map h.comap.toRingHom)
  eff

end OAI.NumberTheory.Transcendence.Rect.Eqns
