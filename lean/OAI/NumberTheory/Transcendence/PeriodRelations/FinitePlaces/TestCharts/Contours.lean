module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalInt.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Rep

/-!
# The two contours: open geometry

Common input for the de Rham and finite-level calculations.
Based on S6
(*Effective specialization and period relations at finite places*),
in particular the two contours and the interpolating family.
Here we always use rational coefficients (over ℤ localized at p).

* `Slide` is an interpolating family in variable x.
* `Door` is a family of opens in variable s for comparing the contours.
* Endpoints are 0,p (`false`, `true`) in either variable.
* `edge T`: endpoints of slide, i.e., standard object at x=0 and
  test T at x=p.
* `entry`: endpoint maps into the second family, defined on open
  complements in the slide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts

open AlgebraicGeometry CategoryTheory Effective Polynomial

section

variable {R : Type} [CommRing R]

/-- Family over the affine line constant with fiber A. -/
abbrev ramp (A : SchFT R) := A.baseChange (Sp.map Polynomial.C)

/-- Regard as scheme over R. -/
abbrev total (V : SchFT R[X]) : SchFT R := (RingView.poly R).post V

abbrev rampCart (A : SchFT R) := A.cart (Sp.map Polynomial.C)

/-- Projection induced by a map into a constant family. -/
def rampProj {A : SchFT R} {V : SchFT R[X]} (f : V ⟶ ramp A) :
    total V ⟶ A :=
  ⟨f.hom ≫ (rampCart A).hom,
    by rw [Category.assoc, (rampCart A).pb.w, ← Category.assoc, f.over]; rfl⟩

lemma eval_over (x : R) :
    Sp.map (evalRingHom x) ≫ Sp.map C = 𝟙 _ := by
  rw [← Sp.map_comp, ← Sp.map_id]
  congr 1
  exact RingHom.ext fun _ => eval_C

/-- From evaluation fiber. -/
def rampInc {A : SchFT R} {V : SchFT R[X]} {x : R}
    (j : SFT.Cart (Sp.map (evalRingHom x)) A V) : A ⟶ total V :=
  ⟨j.hom, show j.hom ≫ V.π ≫ _ = _ by rw [j.pb.w_assoc, eval_over, Category.comp_id]⟩

end

variable {p : ℕ} [Fact p.Prime]

/-- Test over p-local integers. -/
abbrev QTest (p : ℕ) [Fact p.Prime] := Test (LocalInt p) p

abbrev std (T : QTest p) := (Test.standard (LocalInt p) T.r).obj

/-- The two endpoints in either variable. -/
def endpt (p : ℕ) : Bool → ℕ := fun i => cond i p 0

@[simp] lemma endpt_false (p : ℕ) : endpt p false = 0 := rfl

@[simp] lemma endpt_true (p : ℕ) : endpt p true = p := rfl

abbrev endInc (p : ℕ) [Fact p.Prime] (i : Bool) :=
  Sp.map (evalRingHom (endpt p i : LocalInt p))

/-- Endpoint objects. -/
def edge (T : QTest p) : Bool → SchFT (LocalInt p)
  | false => std T
  | true => T.src.obj

instance (T : QTest p) (i) : AGFrame (edge T i) := by
  cases i <;> unfold edge <;> infer_instance

def edgeMap (T : QTest p) : (i : Bool) → (edge T i ⟶ std T)
  | false => 𝟙 _
  | true => T.f

/-- Slide from standard object to test, étale, trivial mod p. -/
structure Slide (T : QTest p) where
  U : SchFT (LocalInt p)[X]
  [frame : AGFrame U]
  affine : IsAffine U.X
  u : U ⟶ ramp (std T)
  nhd : IsNeighborhood p u.hom
  endCart (i : Bool) : SFT.Cart (endInc p i) (edge T i) U
  base (i : Bool) : rampInc (endCart i) ≫ rampProj u = edgeMap T i

attribute [instance] Slide.frame Slide.affine

instance {T : QTest p} (L : Slide T) : Etale L.u.hom := L.nhd.etale

variable {T : QTest p}

namespace Slide

variable (L : Slide T)

abbrev all := total L.U

abbrev proj := rampProj L.u

abbrev inc (i) := rampInc (L.endCart i)

/-- Open in which x-a is invertible. -/
def omitAt (a : LocalInt p) : L.U.X.Opens :=
  L.U.π ⁻¹ᵁ PrimeSpectrum.basicOpen (X - C a)

/-- x≠0 or x≠0,p. -/
def region : Bool → L.U.X.Opens
  | false => L.omitAt 0
  | true => L.omitAt 0 ⊓ L.omitAt p

/-- Entry domains as schemes over p-local integers. -/
abbrev dom (i : Bool) := L.all.openSub (L.region i)

abbrev sub (i : Bool) := L.all.openImm (L.region i)

/-- Further restriction to avoid both omissions. -/
def drop : L.dom true ⟶ L.dom false :=
  (L.sub true).openLift _
    (fun _ _ => inf_le_left (a := L.omitAt 0) (b := L.omitAt p) (Subtype.prop _))

lemma drop_sub : L.drop ≫ L.sub false = L.sub true :=
  SFT.Hom.openLift_imm ..

end Slide

abbrev reduction (p : ℕ) [Fact p.Prime] :=
  Sp.map (Ideal.Quotient.mk (Ideal.span {(p : LocalInt p)}))

/-- Family in s for probes, with charts at both ends.
The two entries agree where comparable mod p. -/
structure Door (L : Slide T) where
  V : SchFT (LocalInt p)[X]
  [frame : AGFrame V]
  affine : IsAffine V.X
  v : V ⟶ ramp L.all
  etale : Etale v.hom
  entry (i : Bool) : L.dom i ⟶ total V
  side (i : Bool) : (entry i).hom ≫ V.π = (L.dom i).π ≫ endInc p i
  slide (i : Bool) : entry i ≫ rampProj v = L.sub i
  agree :
    ((L.dom true).cart (reduction p)).hom ≫ (L.drop ≫ entry false).hom =
      ((L.dom true).cart (reduction p)).hom ≫ (entry true).hom

attribute [instance] Door.frame Door.affine Door.etale

variable {L : Slide T}

abbrev Door.all (D : Door L) := total D.V

abbrev Door.proj (D : Door L) := rampProj D.v

instance : ERep (Slide T) :=
  ⟨fun L => schemeData L.U ∧ₑ getE L.u ∧ₑ getE L.endCart⟩

instance : ERep (Door L) :=
  ⟨fun D => schemeData D.V ∧ₑ getE D.v ∧ₑ getE D.entry⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts
