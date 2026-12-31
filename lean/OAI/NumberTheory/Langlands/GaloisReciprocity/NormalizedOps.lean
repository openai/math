module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ProjectionOps
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge

/-! Compatibility with operations as in P8. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup Selection

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F]
  (e : ClosureHom ℚ F)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
  (w : ℤ) (X : FRep (QpBar p) (AbsGal F))

/-- Normalized assignment by Satake. -/
def assign : Isobar F := Classical.epsilon (IsobarMatch ι X w)

variable [PeriodRings] [HasCoeff K]

/-- Operations on a homogeneous geometric representation with assigned weight.
Expressed via equality of the unitary isobar or its coefficient. -/
structure NormalizedOps : Prop where
  matches_iff (I : Isobar F) : IsobarMatch ι X w I ↔ I = assign ι w X
  prod {Y : FRep (QpBar p) (AbsGal F)} (hy : Good ι w Y) :
    Good ι w (X.prod Y) ∧
    assign ι w (X.prod Y) =
      assign ι w X + assign ι w Y
  tensor {v : ℤ} {Y : FRep (QpBar p) (AbsGal F)} (hy : Good ι v Y) :
    Good ι (w+v) (X.tensor Y) ∧
    (assign ι (w+v) (X.tensor Y)).globalParam K e =
      ((assign ι w X).globalParam K e) * (assign ι v Y).globalParam K e
  dual :
    Good ι (-w) X.dual ∧
    (assign ι (-w) X.dual).globalParam K e =
      ((assign ι w X).globalParam K e).dual
  tate (n : ℤ) :
    Good ι (w - 2*n) (X.tate n) ∧
    assign ι (w - 2*n) (X.tate n) =
      assign ι w X
  res {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc K e e') :
    Good ι w (X.galRes a.f) ∧
    (assign ι w (X.galRes a.f)).globalParam K e' =
      ((assign ι w X).globalParam K e).comp a.map
  ind {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc K e' e) :
    Good ι w (X.galInd a.f) ∧
    (assign ι w (X.galInd a.f)).globalParam K e' =
      ((assign ι w X).globalParam K e).ind a.map

variable [HasLoc K] [LocalWDData] [Corr K] [ParamCorr K] [LocCompatible K] [LocSM1 K]
  [GeoAPI] [TensorSS] [IndGeomAPI] [IndFrobAPI] [IsobarSatake]
  [ArchAPI K] [SatakeAPI K] [LiftAPI K] [Weak K] [ArchMatch K]
  [FinMatch K] [NormInputs] [IsobarReciprocity]

variable {ι w X}

omit [GeoAPI] [TensorSS] [IndGeomAPI] [IndFrobAPI] in
private lemma formula (h : Good ι w X) :
    (assign ι w X).globalParam K e = (aut K e ι X).twist ((w : ℂ)/2) :=
  (isobarMatch_iff h.geom h.wt).mp
    (Classical.epsilon_spec (IsobarReciprocity.result h.geom h.wt).1.exists)

theorem normalizedOps (h : Good ι w X) : NormalizedOps K e ι w X := by
  have s := satake K e ι h.geom
  have a := formula K e h
  constructor
  · intro I
    rw [isobarMatch_iff (K := K) (e := e) h.geom h.wt, ← a,
      (Isobar.globalParam_injective K e).eq_iff]
  · intro Y hy
    have h' : Good ι w (X.prod Y) := ⟨h.ss.prod hy.ss, h.geom.prod hy.geom, h.wt.prod hy.wt⟩
    refine ⟨h', Isobar.globalParam_injective K e ?_⟩
    have add (I J : Isobar F) :
        (I + J).globalParam K e = I.globalParam K e + J.globalParam K e := by
      simp [Isobar.globalParam]
    rw [formula K e h', (s.prod (satake K e ι hy.geom)).aut_eq, add, Param.add_twist,
      a, formula K e hy]
  · intro v Y hy
    refine ⟨h.tensor hy, ?_⟩
    rw [formula K e (h.tensor hy), (s.tensor (satake K e ι hy.geom)).aut_eq, a,
      formula K e hy, Param.twist_mul_twist, Int.cast_add, add_div]
  · refine ⟨h.dual, ?_⟩
    rw [formula K e h.dual, s.dual.aut_eq, a, Param.dual_twist, Int.cast_neg, neg_div]
  · intro n
    have h' : Good ι (w - 2*n) (X.tate n) := ⟨h.ss.twist _, h.geom.tate _, h.wt.tate _⟩
    refine ⟨h', Isobar.globalParam_injective K e ?_⟩
    rw [formula K e h', (s.tate n).aut_eq, a, Param.twist_twist]
    push_cast; ring_nf
  · intro E _ _ e' b
    refine ⟨h.res b.f, ?_⟩
    rw [formula K e' (h.res b.f), (s.res h.geom.finitelyRamified b).aut_eq, a,
      Param.comp_twist _ _ _ (fun _ => rfl)]
  · intro E _ _ e' b
    refine ⟨h.ind b.f, ?_⟩
    rw [formula K e' (h.ind b.f), (s.ind h.geom.finitelyRamified b).aut_eq, a,
      Param.twist_ind _ _ (fun _ => rfl)]

end OAI.NumberTheory.Langlands.GaloisReciprocity
