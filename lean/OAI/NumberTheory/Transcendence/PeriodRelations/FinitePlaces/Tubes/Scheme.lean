module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.EtaleRigidity
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.CellRelations
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.ValuationBase.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Verdier

/-!
# Scheme of a tube

For a PolynomialModel model, we use étale cochains of this scheme as
our model of the étale cochains of the associated analytic space.

This file provides the definitions and properties of the scheme-theoretic model.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes

/-! ### Functors -/

variable {R : Type} [CommRing R] {p : ℕ} {D E : PolynomialModel R p}

/-- Associate the scheme to a model. -/
@[implicit_reducible] def model : PolynomialModel R p ⥤ Scheme.{0} where
  obj D := Sp D.A
  map f := Sp.map f.rh
  map_id _ := Sp.map_id
  map_comp _ _ := Sp.map_comp _ _

instance (D : PolynomialModel R p) : IsAffine (model.obj D) := by
  change IsAffine (Sp _)
  infer_instance

@[implicit_reducible] def modelOver (D : PolynomialModel R p) :
    model.obj D ⟶ Sp R := Sp.map (algebraMap R D.A)

@[reassoc (attr := simp)]
theorem model_over (f : D ⟶ E) :
    model.map f ≫ modelOver E = modelOver D := by
  change Sp.map f.rh ≫ Sp.map _ = Sp.map _
  rw [← Sp.map_comp]
  congr 1
  exact RingHom.ext f.algh.commutes

/-- Associate the affine henselization. -/
@[implicit_reducible] def jacket : PolynomialModel R p ⥤ Scheme.{0} where
  obj D := Hen p (model.obj D)
  map f := Hen.map p (model.map f)
  map_id _ := by rw [model.map_id, Hen.map_id]
  map_comp _ _ := by rw [model.map_comp, Hen.map_comp]

instance (D : PolynomialModel R p) : IsAffine (jacket.obj D) := by
  change IsAffine (Hen _ _)
  infer_instance

@[implicit_reducible] def jacketMap : jacket ⟶ model (R := R) (p := p) where
  app D := Hen.π p (model.obj D)
  naturality _ _ f := Hen.naturality p (model.map f)

/-- The scheme of a tube: generic fiber (invert p)
of the henselization along p. We will compare its étale
cochains with those of the analytic tube. -/
@[implicit_reducible] def tube : PolynomialModel R p ⥤ Scheme.{0} where
  obj D := (high p).on (jacket.obj D)
  map f := (high p).map (jacket.map f)
  map_id _ := by rw [jacket.map_id, Zone.map_id]
  map_comp _ _ := by rw [jacket.map_comp, Zone.map_comp]

instance (D : PolynomialModel R p) : IsAffine (tube.obj D) := by
  change IsAffine ((high p).on _)
  infer_instance

@[implicit_reducible] def tubeIncl : tube ⟶ jacket (R := R) (p := p) where
  app D := (high p).incl (jacket.obj D)
  naturality _ _ _ := Zone.map_incl ..

@[implicit_reducible] def tubeMap : tube ⟶ model (R := R) (p := p) :=
  tubeIncl ≫ jacketMap

lemma generic (s : ValuationBase) : IsGeneric s.p s.gen :=
  high_map_loc s.p

lemma special (s : ValuationBase) : IsSpecial s.p s.spc :=
  IsSpecial.of_sp s.i s.i_surj (CharP.cast_eq_zero ..)
    (fun x hx => (s.nilstep x hx).imp (fun _ => Ideal.mem_span_singleton.mpr))

lemma high_tube (D : PolynomialModel R p) : InRegion (High p) (tube.obj D) :=
  (high p).mem _

def tubeOver (s : ValuationBase) (D : PolynomialModel s.O s.p) :
    tube.obj D ⟶ s.E :=
  (generic s).lift (tubeMap.app D ≫ modelOver D) (high_tube D)

@[reassoc (attr := simp)]
lemma tubeOver_gen (s : ValuationBase) (D : PolynomialModel s.O s.p) :
    tubeOver s D ≫ s.gen = tubeMap.app D ≫ modelOver D :=
  (generic s).lift_comp ..

@[reassoc (attr := simp)]
lemma tube_over (s : ValuationBase) {D E : PolynomialModel s.O s.p} (f : D ⟶ E) :
    tube.map f ≫ tubeOver s E = tubeOver s D := by
  rw [← cancel_mono s.gen, Category.assoc, tubeOver_gen, tubeOver_gen,
    tubeMap.naturality_assoc, model_over]

lemma tubeIncl_sq (f : D ⟶ E) :
    IsPullback (tube.map f) (tubeIncl.app D) (tubeIncl.app E) (jacket.map f) :=
  Zone.sq ..

lemma tube_sq (s : ValuationBase) (D : PolynomialModel s.O s.p) :
    IsPullback (tubeOver s D) (tubeIncl.app D) s.gen
      (jacketMap.app D ≫ modelOver D) :=
  (generic s).isPullback ((high s.p).region _) (by
    rw [tubeOver_gen, tubeMap, NatTrans.comp_app, Category.assoc])

lemma frac (s : ValuationBase) : IsFractionRing s.O s.η :=
  let h := powers_le_nonZeroDivisors_of_noZeroDivisors s.p_ne
  IsLocalization.of_le _ _ h
    (fun _ hx => isUnit_iff_ne_zero.mpr <| map_ne_zero_of_mem_nonZeroDivisors _ (IsLocalization.injective _ h) hx)

lemma unit (s : ValuationBase) {n : ℕ} (h : ¬ s.p ∣ n) : IsUnit (n : s.O) := by
  apply isUnit_of_map_unit s.i
  rw [map_natCast, isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff _ s.p]
  exact h

lemma high_pull [Rigidity] (s : ValuationBase) {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ s.S) [Smooth f] {n : ℕ} (hn : ¬ s.p ∣ n) :
    (Et.pull (ZMod n) ((high s.p).incl (Hen s.p X))).Qiso :=
  have := frac s
  Rigidity.high s.η s.p f (unit s hn)

instance (D : PolynomialModel R p) [Algebra.Smooth R D.A] :
    Smooth (modelOver D) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

lemma tubeIncl_pull [Rigidity] (s : ValuationBase) (D : PolynomialModel s.O s.p)
    [Algebra.Smooth s.O D.A] {n : ℕ} (hn : ¬ s.p ∣ n) :
    (Et.pull (ZMod n) (tubeIncl.app D)).Qiso :=
  high_pull s (modelOver D) hn

/-! ### Finitary properties -/

/-- Uniform cohomological bound for the scheme of the tube,
also relatively. -/
class TubeBound : Prop where
  relative (s : ValuationBase) (σ : s.η →+* ℂ) (D : PolynomialModel s.O s.p)
      {Y T : Scheme.{0}} [IsAffine T]
      {g : T ⟶ s.E} [Smooth g]
      {l : Y ⟶ tube.obj D} {r : Y ⟶ T}
      (sq : IsPullback l r (tubeOver s D) g) :
    ∃ b : ℤ, ∀ i > b, ∀ n : ℕ, n ≠ 0 → Subsingleton (Et.cohom (ZMod n) Y i)

lemma TubeBound.tube [TubeBound] (s : ValuationBase) (σ : s.η →+* ℂ) (D : PolynomialModel s.O s.p) :
    ∃ b : ℤ, ∀ i > b, ∀ n : ℕ, n ≠ 0 →
      Subsingleton (Et.cohom (ZMod n) (Tubes.tube.obj D) i) :=
  TubeBound.relative s σ D (g := 𝟙 _) (l := 𝟙 _) (r := tubeOver s D)
    (.of_horiz_isIso ⟨by simp⟩)

/-- Effective model relations.

"Almost" uniformly in the level: multiplied by a fixed integer
not depending on degree or level.
-/
class TubeEt : Prop where
  unit (s : ValuationBase) :
    IsIso (tubeOver s (𝟙_ _))
  vanish (s : ValuationBase) (A : Cell (PolynomialModel s.O s.p))
      (h : LocalMotives.V.Null PolynomialModel.RelBall A) :
    ∃ N : ℕ, N ≠ 0 ∧
      ∀ (n : ℕ), (¬ s.p ∣ n) →
        ∀ i (x : A.HEX tube (ZMod n) i), N • x = 0

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
