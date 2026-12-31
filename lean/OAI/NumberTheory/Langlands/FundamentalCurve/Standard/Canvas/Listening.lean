module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Rings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hear
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Single cell criterion for hearing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] {C : Canvas k}
variable {i j l : Shape}

def lc {R : Type} [CommRing R] {e : R} (he : IsIdempotentElem e) : LCQ R :=
  LCQ.mk _ (LocallyConstant.charFn ℚ
    (PrimeSpectrum.isClopen_iff.mpr ⟨_,he,rfl⟩)).isLocallyConstant

theorem lc_in {R : Type} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (p : PrimeSpectrum R) (h : e ∉ p.asIdeal) : lc he p = 1 :=
  Set.indicator_of_mem (show p ∈ (PrimeSpectrum.basicOpen e : Set _) from h) (fun _ => (1 : ℚ))

theorem lc_out {R : Type} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (p : PrimeSpectrum R) (h : e ∈ p.asIdeal) : lc he p = 0 :=
  Set.indicator_of_notMem (show p ∉ (PrimeSpectrum.basicOpen e : Set _) from not_not.mpr h) (fun _ => (1 : ℚ))

abbrev twins (R : CommAlgCat.{0} k) := CommAlgCat.of k (R × R)
abbrev double (R : CommAlgCat.{0} k) : R ⟶ twins R :=
  CommAlgCat.ofHom ((AlgHom.id k R).prod (AlgHom.id k R))
def firstLC (R : CommAlgCat.{0} k) : LCQ (twins R) :=
  lc (show IsIdempotentElem ((1,0) : R × R) by simp [IsIdempotentElem])

variable [Points k]
abbrev cutP {R : CommAlgCat.{0} k} (c : LCQ R) (x : Phi R) : Phi R := c • x

def firstP {R : CommAlgCat.{0} k} (x : Phi R) : Phi (twins R) :=
  cutP (firstLC R) (Phi.map (double R) x)
/-- All-phase input whose restriction to some cell detects y. -/
structure Ear (Z : C.Zones) (L : C.Lab) (S : Cof) (y : C.Height) where
  i : C.pool.I
  u : C.Dial
  stock : L.Stock i u
  cell : Set (C.GroupAt S)
  reg : L.reg S (C.proj S ⁻¹' cell)
  thin : ThinCell cell
  R : CommAlgCat.{0} k
  x : Phi R
  τ : twins R →ₐ[k] C.d.R
  rat : C.high.Rational τ
  ok q : C.X.OK S.val (τ (q,q))
  strict q : (Z.scores (right S)).Strict (τ (q,q))
  wire q : τ (q,q) ∈ C.d.onWord {i}
  comm q d : L.reg S d → Commute (τ (q,q)) (u d)
  event : τ (1,0) = u (C.proj S ⁻¹' cell)
  hit : ⟪y,C.high.v C.d τ (firstP x)⟫_ℂ ≠ 0

/-- Criterion for density of twisted extraction on the right. -/
def Listens (Z : C.Zones) (L : C.Lab) : Prop :=
  ∀ S (y : C.Height),
    (∀ u, C.proj S u = 1 → C.D.sc.stPull (1,u) y = y) → y ≠ 0 →
      Nonempty (Ear Z L S y)
variable {Z : C.Zones} {L : C.Lab} {S : Cof} {y : C.Height}
    (e : Ear Z L S y)

omit [Points k] in
private theorem lift {R : CommAlgCat.{0} k} (τ : R →ₐ[k] C.d.R)
    (h : ∀ q, τ q ∈ (C.read i).range) :
    ∃ f : R ⟶ C.pit i, ∀ q, C.read i (f q) = τ q :=
  let t := AlgEquiv.ofInjective (C.read i) (C.injective i)
  ⟨CommAlgCat.ofHom (t.symm.toAlgHom.comp (τ.codRestrict _ h)),fun _ =>
    congrArg Subtype.val (t.apply_symm_apply _)⟩

def localCell {R : CommAlgCat.{0} k} (f : twins R ⟶ C.pit i) : Step (C.pit i) :=
  Steps.ofLCQ (LCQ.map f.hom.toRingHom (firstLC R))

omit [Points k] in
private theorem is_cell {R : CommAlgCat.{0} k} {U : Set (C.GroupAt S)}
    (t : L.toEvents.Signal i S) (r : L.reg S (C.proj S ⁻¹' U))
    (f : twins R ⟶ C.pit i) (h : f (1,0) = t.elt (C.proj S ⁻¹' U)) :
    CellStep t.value U (localCell f) := by
  constructor
  intro p
  by_cases w : t.On p (C.proj S ⁻¹' U)
  · left; refine ⟨?_,closure_mono (Set.image_preimage_subset ..) (t.here p _ r w)⟩
    rw [localCell,Steps.ofLCQ_apply,LCQ.map_apply,firstLC]
    rw [lc_in, Rat.cast_one]
    change f (1,0) ∉ p.asIdeal
    rw [h]
    exact w
  · right; refine ⟨?_,closure_mono (Set.image_preimage_subset ..)
      (t.here p _ (L.compl r) (t.compl p r w))⟩
    rw [localCell,Steps.ofLCQ_apply,LCQ.map_apply,firstLC]
    rw [lc_out, Rat.cast_zero]
    change f (1,0) ∈ p.asIdeal
    rw [h]
    exact not_not.mp w

open Cardinal in
private theorem Ear.start (h : C.Solid) :
    ∃ (n : C.pool.Move) (a : L.Flag S S) (f : e.R ⟶ C.pit (right S)),
      a.u = C.advance e.u 0 n ∧
      ∀ x, C.read _ (f x) = C.d.move n (e.τ (x,x)) ∧
        (Z.scores (right S)).Strict (C.read _ (f x)) := by
  obtain ⟨n,a,_,_,ha,w⟩ := L.flag_writes h e.stock (Set.range (fun x => e.τ (x,x)))
    (by rintro _ ⟨x,rfl⟩; exact e.ok x)
    (by rintro _ ⟨x,rfl⟩; exact e.wire x)
    (by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact (Commute.all _ _).map e.τ)
    (by rintro _ ⟨x,rfl⟩; exact e.comm x)
    ∅ (by
      rw [mk_eq_zero _]; exact zero_lt_one.trans
        (one_lt_aleph0.trans (aleph0_lt_continuum.trans C.pool.large)))
  obtain ⟨f,t⟩ := lift (i := right S)
    ((C.d.move n).comp (e.τ.comp (double _).hom)) fun x =>
      let ⟨_,_,h⟩ := w _ ⟨x,rfl⟩; ⟨_,h⟩
  exact ⟨n,a,f,ha,fun x => ⟨t x, by rw [t]; exact ((C.X.sc.pres_move n).restrict Z.standard).strict (e.strict x)⟩⟩
theorem Ear.windows [C.high.HasSt C.d] (h : C.Solid) (p : C.Plan (C.lane S)) :
    ∃ (a : L.Flag S S) (f : e.R ⟶ C.pit (right S)) (g : twins e.R ⟶ C.pit (mid S)),
      (∀ x, (Z.scores (right S)).Strict (C.read _ (f x))) ∧
      double _ ≫ g = f ≫ C.base _ p ∧
      CellStep (a.value (by rfl) _ p) e.cell (localCell g) ∧
      ⟪y, C.high.v C.d (R := C.pit (mid S)) (C.read _)
        (Phi.map g (firstP e.x))⟫_ℂ ≠ 0 := by
  obtain ⟨n,a,f,r,q⟩ := e.start h
  let m := C.rm _ p * n
  let d := C.proj S ⁻¹' e.cell
  let t := a.signal (by rfl) _ p
  let τ := (C.d.move m).comp e.τ
  have label : C.label (C.lane S) = 1 := rfl
  have diag (x) : C.read _ (C.base _ p (f x)) = τ (x,x) := by
    refine (C.read_map (C.lane S) p (f x)).trans ?_
    rw [label,C.D.sc.tr_one (C.rat ..), (q x).1]
    exact (C.d.move_mul ..).symm
  have cell : C.read _ (t.elt d) = τ (1,0) := by
    rw [t.read e.reg]
    change C.d.move (C.rm _ p) (C.D.sc.tr 1 (a.u d)) =
      C.d.move m (e.τ (1,0))
    rw [C.D.sc.tr_one (L.unary a.stock _ |>.hard e.reg).rat, e.event, r]
    change C.d.move _ (C.d.move n (C.D.sc.tr 1 (e.u d))) = _
    rw [C.D.sc.tr_one (L.unary e.stock _ |>.hard e.reg).rat]
    exact (C.d.move_mul ..).symm
  obtain ⟨g,b⟩ := lift (i := mid S) τ (by
    rintro ⟨x,z⟩
    have l (i) : τ (i,i) ∈ (C.read (mid S)).range := ⟨_,diag i⟩
    rw [show ((x,z) : twins e.R) = (z,z)+(1,0)*(x-z,x-z) by
      exact Prod.ext (by simp) (by simp),map_add,map_mul]
    exact add_mem (l _) (mul_mem (show τ (1,0) ∈ (C.read (mid S)).range from ⟨_,cell⟩) (l _)))
  refine ⟨a,f,g,fun x => (q x).2, ConcreteCategory.hom_ext _ _ (fun x =>
    C.injective _ ((b _).trans (diag x).symm)),
    is_cell t e.reg _ (C.injective _ ((b _).trans cell.symm)),?_⟩
  have cr : C.high.Rational (R := C.pit (mid S)) (C.read _) := C.rat _
  have eq : (C.read (mid S)).comp g.hom = τ := AlgHom.ext b
  rw [← cr.v_comp,eq,e.rat.v_move]
  exact e.hit
section Physical

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
    {R : CommAlgCat.{0} k}

omit [HaveOmega k] [RatPSD.StepAction] in
private theorem travel_point {X Y : Desk k} [X.Valid] [Y.Valid] {c f}
    (w : X.Maps Y c f) x :
    w.travel (X.point x) = Y.point (Phi.map f x) := by
  change w.travel (X.q.of (Phi.map X.inc x)) =
    Y.q.of (Phi.map Y.inc (Phi.map f x))
  rw [w.travel_of, ← Phi.map_comp,← Phi.map_comp,w.extends_total.comm]

private theorem point_mem {X : Desk k} [X.Working] (h : X.Features)
    (f : R ⟶ X.R) (strict : ∀ q, X.strict (f q)) (p) :
    X.point (Phi.map f p) ∈ X.room.D :=
  h.dmem _ ⟨Phi.map (CommAlgCat.ofHom (f.hom.codRestrict X.d.pb
    (fun q => h.pb _ (strict q)))) p,
    (Phi.map_comp _ _ _).symm⟩

omit [HaveOmega k] [Points.HeightAPI k] in
private theorem room_act {X : Desk k} [X.Working]
    (c : LCQ X.R) (x : Phi X.R) :
    X.room.act (Steps.ofLCQ c) (X.point x) = X.point (cutP c x) := by
  change X.raw.lcq.action
    (Steps.ofLCQ (LCQ.map X.inc.hom.toRingHom c)) (X.q.of (Phi.map X.inc x)) =
    X.q.of (Phi.map X.inc (cutP c x))
  refine (X.raw.lcq.action_ofLCQ _ _).trans ?_
  exact congrArg X.q.of (Phi.map_lcq_smul _ _ _).symm
variable [Pinching k] (U : C.Scorebook) [∀ i, (Z.desk U i).Working]
  (a : C.Amplifies) (b : C.Baton) [C.high.HasSt C.d]

theorem hears (h : Z.Placed U) (l : Listens Z b.lab) :
    (tune Z U a).Hears b := by
  intro S p _ y hy n
  obtain ⟨e⟩ := l S y hy n
  obtain ⟨t,f,g,s,d,c,v⟩ := e.windows b.solid p
  let X := Z.desk U (right S)
  let Y := Z.desk U (mid S)
  have r : X.point (Phi.map f e.x) ∈ X.room.D :=
    point_mem (h.equipped (right S)).features f s _
  refine ⟨t,⟨_,r⟩,_,e.thin,_,c,?_⟩
  have : Y.meter.HasSt Y.D := inferInstanceAs (C.high.HasSt C.d)
  change ⟪y,Y.proj (Y.room.act (localCell g)
    ((maps Z U a _ p).travel (X.point (Phi.map f e.x))))⟫_ℂ ≠ 0
  erw [travel_point, ← Phi.map_comp]
  erw [← d,Phi.map_comp,localCell, room_act,Y.proj_point]
  unfold cutP
  rw [← Phi.map_lcq_smul]
  exact v
end Physical
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
