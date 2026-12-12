module

public import OAI.NumberTheory.Transcendence.PeriodSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-!
# Framed atlases of period systems

A common Betti basis on the universal cover gives a pointwise Hodge torus
action and rational transition matrices. Algebraic de Rham frames on affine
probes compare with this Betti basis and are compatible with restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Groups Matrix

/-- Marked Betti data (with Hodge structures). The rational fiber is
presented on a single basis over the universal cover.

* `torus`: Deligne bigrading (Hodge torus action).
* `shift`: taking Betti coordinates at `t` to ones at `u`, over the same point.

-/
structure MarkedBettiData (W : MarkedBase) (n : Type) [DecidableEq n] [Fintype n] where
  torus : W.Cover → HT → GL n ℂ
  shift : (t u : W.Cover) → W.coveringPoint t = W.coveringPoint u → GL n ℂ

variable {V W : MarkedBase} {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace MarkedBettiData
variable (M : MarkedBettiData W n)

/-- Rational local system by transition matrices, coherently transporting
the pointwise torus data. -/
structure Valid : Prop where
  rat (t u h) : IsRationalPoint ℚ (M.shift t u h)
  lc : IsLocallyConstant (fun p : {p : W.Cover × W.Cover // W.coveringPoint p.1 = W.coveringPoint p.2} =>
    M.shift _ _ p.property)
  trans (t u v h k) :
    M.shift u v k * M.shift t u h = M.shift t v (h.trans k)
  comm (t u h z) : M.shift t u h * M.torus t z = M.torus u z * M.shift t u h

/-- Fiber Mumford–Tate group: rational algebraic group closure. -/
def mt (t : W.Cover) : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range (M.torus t))

/-- The supremum of the fiber Mumford–Tate groups. -/
def supMumfordTateGroup : Subgroup (GL n ℂ) :=
  ⨆ t, M.mt t

theorem mt_le_supMumfordTateGroup (t : W.Cover) : M.mt t ≤ M.supMumfordTateGroup :=
  le_iSup M.mt t

theorem torus_mem_mt (t : W.Cover) (z : HT) : M.torus t z ∈ M.mt t :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self z)

end MarkedBettiData

namespace AffineProbe
variable (P : AffineProbe W K)

theorem coveringPoint_eq_of_eval_eq {u v : P.LiftedPoint} (h : P.eval u = P.eval v) :
    W.coveringPoint (P.lift u) = W.coveringPoint (P.lift v) := by
  have hs : P.point u = P.point v := Sol.equivAlgHom.injective h
  exact Subtype.ext (by rw [P.coveringPoint, P.coveringPoint, hs])

/-- Comparison from fixed Betti to current de Rham coordinates;
and torus action on the Betti side. At marked complex points. -/
abbrev Frame (n : Type) [DecidableEq n] [Fintype n] :=
  P.LiftedPoint → RSys ⊤ HT n

variable {P}

/-- `d` takes de Rham coordinates from first to second frame. -/
def Frame.Changes (X Y : P.Frame n) (d : GL n P.A) : Prop :=
  ∀ v, (Y v).P = (GeneralLinearGroup.map (P.eval v).toRingHom d) * (X v).P

/-- Read in a smaller region. -/
def Frame.away (X : P.Frame n) (a : P.A) : (P.away a).Frame n :=
  X ∘ (P.awayMap a).map

end AffineProbe

variable {P : AffineProbe W K}

/-- A frame correctly reads off Betti data
(including compatibility of the comparison across changes of marking). -/
structure MarkedBettiData.AgreesWith (M : MarkedBettiData W n) (X : P.Frame n) : Prop where
  torus (v) : (X v).T = M.torus (P.lift v)
  shift (u v) (h : P.eval u = P.eval v) :
    M.shift _ _ (P.coveringPoint_eq_of_eval_eq h) = (X v).P⁻¹ * (X u).P

-- Adapt HasMHS.mt_eq
theorem MarkedBettiData.AgreesWith.mt {M : MarkedBettiData W n} {X : P.Frame n} (h : M.AgreesWith X) (v : P.LiftedPoint) :
    (X v).mt id = M.mt (P.lift v) := by
  apply le_antisymm
  · apply (X v).mt_minimal id (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
    intro z
    rw [h.torus]
    exact M.torus_mem_mt _ _
  · refine zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr ?_)
      ((X v).zClosed_mt id) ((X v).definedOver_mt id)
    intro z
    rw [← h.torus]
    exact (X v).T_mem_mt id z

/-- Betti data plus atlas for de Rham and comparison.
`IsFrame` means one of the designated algebraic de Rham frames. -/
structure FramedPeriodSystem (W : MarkedBase) (n : Type) [DecidableEq n] [Fintype n] extends MarkedBettiData W n where
  IsFrame : ∀ {K : IntermediateField ℚ ℂ} {P : AffineProbe W K}, P.Frame n → Prop

namespace FramedPeriodSystem
variable (F : FramedPeriodSystem W n)

/-- A valid atlas, coherently reading the Betti data, covering
(each smooth affine has pages on a principal open cover),
closed under pullback, pages related by invertible transition
matrices of regular functions. -/
structure Valid : Prop where
  valid : F.toMarkedBettiData.Valid
  read {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame n} : F.IsFrame X → F.AgreesWith X
  cover {K : IntermediateField ℚ ℂ} (P : AffineProbe W K) :
    Ideal.span {a | ∃ X : (P.away a).Frame n, F.IsFrame X} = ⊤
  via {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L} (g : P.Hom Q) {X : Q.Frame n} :
    F.IsFrame X → F.IsFrame (X ∘ g.map)
  transition {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X Y : P.Frame n} :
    F.IsFrame X → F.IsFrame Y → ∃ d, X.Changes Y d

/-- For reporting a descent property. -/
def HasGaloisDescent : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {X : P.Frame n}, F.IsFrame X →
    ∀ (v : P.LiftedPoint) (σ : GalC), (∀ a, σ (P.eval v a) = P.eval v a) →
      (X v).jump σ ∈ (X v).mt id

/-! ## Operations -/

def ofConst (W : MarkedBase) (X : RSys ⊤ HT n) : FramedPeriodSystem W n where
  torus _ := X.T
  shift _ _ _ := 1
  IsFrame Y := Y = fun _ => X

def unit (W : MarkedBase) : FramedPeriodSystem W Unit := ofConst W (RSys.unit ..)

def tate (W : MarkedBase) : FramedPeriodSystem W Unit := ofConst W (archTate ⊤)

def zero (W : MarkedBase) : FramedPeriodSystem W Empty := ofConst W (RSys.trivialSys ..)

def sum (G : FramedPeriodSystem W m) : FramedPeriodSystem W (n ⊕ m) where
  torus t z := glSum (F.torus t z, G.torus t z)
  shift t u h := glSum (F.shift t u h, G.shift t u h)
  IsFrame {_} {P} Z := ∃ (X : P.Frame n) (Y : P.Frame m), F.IsFrame X ∧ G.IsFrame Y ∧
    Z = fun v => (X v).sum (Y v)

def tensor (G : FramedPeriodSystem W m) : FramedPeriodSystem W (n × m) where
  torus t z := glTens (F.torus t z, G.torus t z)
  shift t u h := glTens (F.shift t u h, G.shift t u h)
  IsFrame {_} {P} Z := ∃ (X : P.Frame n) (Y : P.Frame m), F.IsFrame X ∧ G.IsFrame Y ∧
    Z = fun v => (X v).tens (Y v)

def dual : FramedPeriodSystem W n where
  torus t z := glDual (F.torus t z)
  shift t u h := glDual (F.shift t u h)
  IsFrame {_} {P} Z := ∃ X : P.Frame n, F.IsFrame X ∧ Z = fun v => (X v).dual

def reindex (e : n ≃ m) : FramedPeriodSystem W m where
  torus t z := glReindex e (F.torus t z)
  shift t u h := glReindex e (F.shift t u h)
  IsFrame {_} {P} Z := ∃ X : P.Frame n, F.IsFrame X ∧ Z = fun v => (X v).reindex e

end FramedPeriodSystem

theorem MarkedBaseMap.coveringPoint_lift_eq (j : MarkedBaseMap V W) {t u : V.Cover} (h : V.coveringPoint t = V.coveringPoint u) :
    W.coveringPoint (j.lift t) = W.coveringPoint (j.lift u) :=
  Subtype.ext (by rw [j.coveringPoint, j.coveringPoint, h])

def FramedPeriodSystem.pull (F : FramedPeriodSystem W n) (j : MarkedBaseMap V W) : FramedPeriodSystem V n where
  torus t := F.torus (j.lift t)
  shift _ _ h := F.shift _ _ (j.coveringPoint_lift_eq h)
  IsFrame {_} {P} Z := ∃ X : (P.push j).Frame n, F.IsFrame X ∧ Z = X ∘ P.mapPush j

end OAI.NumberTheory.Transcendence.PeriodSystems
