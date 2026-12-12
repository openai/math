module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Maps
import OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps

/-!
# Integral maps and arithmetic transport

An integral matrix induces a map of labels in the reverse direction. If the matrix respects
transport, the map commutes with relabeling on a set in the ultrafilter. This gives image and
preimage formulas for the measured profiles in reference coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Filter Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev dualMap (M : Matrix J I ℤ) (k) : s.wire J k →+ s.wire I k :=
  ComplexDigits.iAct _ Mᵀ

abbrev send (M : Matrix J I ℤ) (i) : (s.wire J).lab i → (s.wire I).lab i :=
  s.dualMap M (s.f.n i)

def Compatible (A : s.Transport I) (B : s.Transport J) (M : Matrix J I ℤ) : Prop :=
  ∀ v, ∀ᶠ i in s.f.V, (B v i).val * M.map Int.cast = M.map Int.cast * (A v i).val

variable (v : p.P)

lemma route_iso (A : s.Transport I) : (s.batch v).QuasiAdditiveEquiv (s.route v A) :=
  .addEquiv (fun i => returning _ (A v i))

omit [DecidableEq I] [DecidableEq J] in
lemma quasi (M : Matrix J I ℤ) : (s.batch v).QuasiAdditive (s.send M) :=
  .of_additive (fun _ => map_add (s.dualMap M _))

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}

lemma square (hc : s.Compatible A B M) :
    (s.batch v).Near (fun i x => s.route v A i (s.send M i x))
      (fun i x => s.send M i (s.route v B i x)) :=
  .of_eventually ((hc v).mono fun _ hi x => returning_iAct _ hi x)

variable {X : Profile s.f.V I} {Y : Profile s.f.V J}

lemma band_display (A : s.Transport I) (hX : X.Tame s.K s.S N) :
    (s.display v A X).Band 0 1 :=
  ((s.m v).band hX).relabel (s.route_iso v A)

lemma arrow (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Arrow s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.Map (s.send M) (s.display v B Y) (s.display v A X) := by
  refine (LimitState.map_from_relabel (s.route_iso v B)).mpr ?_
  exact ((LimitState.map_relabel (s.route_iso v A) _).comp
    ((s.m v).arrow (M := fun _ => M) hX hY h)).of_near (s.square v hc)

lemma push (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Surj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.back (s.send M) 0 (s.display v A X) = s.display v B Y :=
  (LimitState.back_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 0 _).trans <| congrArg _ ((s.m v).back (M := fun _ => M) hX hY h)

lemma pull (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Inj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.forward (s.send M) 1 (s.display v B Y) = s.display v A X :=
  (LimitState.forward_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 1 _).trans <| congrArg _ ((s.m v).forward (M := fun _ => M) hX hY h)

variable {P : Type} {slot : P → p.P} (g : PP s.venue P slot)
    {x : P → Profile s.f.V I} {y : P → Profile s.f.V J}

def Eligible (A : s.Transport I) (x : P → Profile s.f.V I) : Prop :=
  g.Related (s.wire I) (fun z => s.display (slot z) A (x z))

lemma eligible_push (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Surj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (ha : s.Eligible g A x) : s.Eligible g B y :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.push (slot z) hc (hx z) (hy z) (h z))) <|
    g.back ha (s.wire J) (s.dualMap M) 0

lemma eligible_pull (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Inj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (hb : s.Eligible g B y) : s.Eligible g A x :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.pull (slot z) hc (hx z) (hy z) (h z))) <|
    g.forward hb (s.wire I) (s.dualMap M) 1

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
