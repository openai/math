module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-!
# Invariant Hermitian metrics
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

open scoped ComplexOrder

/-- Positive definite Hermitian forms in frame coordinates. -/
abbrev PositiveForm (ι : Type) := {M : Matrix ι ι ℂ // M.PosDef}

/-- Transport a form by a frame. -/
def carryForm (a : FrameGL ι) (M : PositiveForm ι) : PositiveForm ι :=
  ⟨star (a⁻¹).val * M.val * (a⁻¹).val,
   M.property.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (Units.isUnit _))⟩


@[simp] theorem carryForm_one (M : PositiveForm ι) : carryForm 1 M = M :=
  Subtype.ext (by simp [carryForm])

theorem carryForm_mul (a b : FrameGL ι) (M : PositiveForm ι) :
    carryForm (a*b) M = carryForm a (carryForm b M) :=
  Subtype.ext (by simp [carryForm, mul_assoc])

theorem carryForm_continuous {α : Type*} [TopologicalSpace α]
    {a : α → FrameGL ι} {M : α → PositiveForm ι} (ha : Continuous a) (hM : Continuous M) :
    Continuous (fun x => carryForm (a x) (M x)) := by
  have h := Units.continuous_val.comp ha.inv
  exact ((h.star.mul hM.subtype_val).mul h).subtype_mk _

namespace SheetBundle

@[ext]
structure Metric (B : SheetBundle P ι) where
  val (X : D.Test) : C(X.base.space, S → PositiveForm ι)
  natural {X Y : D.Test} (f : X ⟶ Y) (x s) :
    carryForm (B.mat f x s) (val Y (locMap f x) s) = val X x (P.trans f x s)

variable {B B' : SheetBundle P ι}

def Metric.change (m : Metric B) (a : B.Gauge B') : Metric B' where
  val X := ⟨fun x s => carryForm (a.val X x s) (m.val X x s),
    continuous_pi fun s => carryForm_continuous
      ((continuous_apply s).comp (a.val X).continuous)
      ((continuous_apply s).comp (m.val X).continuous)⟩
  natural f x s := by
    simp only [ContinuousMap.coe_mk, ← carryForm_mul]
    rw [← a.natural, carryForm_mul, m.natural]


def Gauge.metricEquiv (a : B.Gauge B') : Metric B ≃ Metric B' where
  toFun m := m.change a
  invFun m := m.change a.symm
  left_inv _ := by ext; simp [Metric.change, Gauge.symm, ← carryForm_mul]
  right_inv _ := by ext; simp [Metric.change, Gauge.symm, ← carryForm_mul]

end SheetBundle

namespace SheetRep

variable (V : SheetRep σ ι)

def Preserves (m : S → PositiveForm ι) : Prop :=
  ∀ g s, carryForm (V.mat g s) (m s) = m (σ g s)

def formAct : ActOn G (S → PositiveForm ι) where
  ap g m t :=
    let s := (σ g)⁻¹ t
    carryForm (V.mat g s) (m s)
  ap_one _ := by funext t; simp
  ap_mul _ _ _ := by funext t; simp [carryForm_mul]
  continuous := by
    apply continuous_pi; intro t
    have lc : IsLocallyConstant (fun p : G × (S → PositiveForm ι) => (σ p.1)⁻¹ t) :=
      (locallyDiscrete (σ.continuous.comp continuous_fst)).comp (fun k => k⁻¹ t)
    exact carryForm_continuous
      (continuous_read (V.mat.continuous.comp continuous_fst) lc)
      (continuous_read continuous_snd lc)

theorem formAct_eq (g : G) (m n) : V.formAct.ap g m = n ↔
    ∀ s, carryForm (V.mat g s) (m s) = n (σ g s) := by
  rw [funext_iff, (EquivLike.surjective (σ g)).forall]
  simp [formAct]

variable {V}

def Preserves.metric {m} (h : V.Preserves m) (L : TransLaw D G) :
    (V.bundle L).Metric where
  val _ := .const _ m
  natural _ _ := h _

end SheetRep


attribute [local instance] metriz_matrix

/-- Metrics are exactly invariant forms on the representation. -/
theorem Universal.metric_read [Finite S] {L : TransLaw D G} {V : SheetRep σ ι}
    (u : Universal L) (a : (V.bundle L).Metric) :
    ∃! m, ∃ h : V.Preserves m, h.metric L = a := by
  let q : L.Section V.formAct := {
    val := a.val
    natural f x := (V.formAct_eq ..).mpr (a.natural f x) }
  have : MetrizableSpace (PositiveForm ι) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨m,⟨hm,he⟩,uniq⟩ := u.fixed _ q
  have h : V.Preserves m := fun g => (V.formAct_eq ..).mp (hm g)
  refine ⟨m, ⟨h, SheetBundle.Metric.ext ?_⟩, ?_⟩
  · funext X
    exact ContinuousMap.ext fun x => (he X x).symm
  rintro n ⟨hn,en⟩
  exact uniq n ⟨fun g => (V.formAct_eq ..).mpr (hn g),
    fun X x => (congrArg (fun b => b.val X x) en).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
