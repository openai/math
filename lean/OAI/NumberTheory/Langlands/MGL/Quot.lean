module

public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.MGL.HaarDefs
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.HaarDefs
public import OAI.GroupTheory.Langlands.LeftActionCosets

/-!
# The automorphic quotient

The left quotient of `G=GL_n(A)` by rational points and the split part of
the center, with its standard Haar measure. We model it in two ways:

* Integrals on `G` itself using a finite measure `autoMeasure` equivalent to
  Haar, disintegrating Haar along the subgroup fibers. Use this only on
  left-invariant functions (or integrands whose *total output* is invariant,
  e.g. products with cancelling central characters).
* The actual quotient space `AutoSpace`, with pushforward `spaceMeasure`.
  The Mathlib type `G ⧸ H` has the opposite convention, so `toAuto` includes
  an inversion. Thus the natural right action by `g` is written `g⁻¹ • x`.

We give definitions without assuming positive rank; properties will usually
require `NeZero n`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open GroupTheory.Langlands

open _root_.MeasureTheory Topology

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

/-- Rational points times positive central scalars. -/
def ratSplit : MGL n F × Multiplicative ℝ →* G where
  toFun x := rat x.1 * split n F x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
    rw [← mul_assoc (rat y.1), ← (split_commute x.2 (rat y.1)).eq, mul_assoc]

lemma ratSplit_apply (x) : ratSplit n F x = rat x.1 * split n F x.2 := rfl

/-- Quotient measure, for integrating invariant functions on G. -/
def autoMeasure : Measure G :=
  letI : MeasurableSpace (MGL n F) := ⊤
  qHaar (ratSplit n F) (Measure.count.prod volume) (adelHaar n F)

instance : SigmaFinite (autoMeasure n F) := by
  let : MeasurableSpace (MGL n F) := ⊤
  unfold autoMeasure
  infer_instance

/-- The automorphic quotient modulo positive split center. -/
abbrev AutoSpace := G ⧸ (ratSplit n F).range

variable {n F} in
/-- Projection to the automorphic quotient. -/
def toAuto : G → AutoSpace n F := leftMk _

/-- Quotient measure (not necessarily a probability measure). -/
def spaceMeasure : Measure (AutoSpace n F) :=
  Measure.map toAuto (autoMeasure n F)

variable {n F}

lemma toAuto_surjective : Function.Surjective (toAuto (n := n) (F := F)) :=
  leftMk_surjective _

lemma toAuto_mul (g g' : G) :
    toAuto (g * g') = g'⁻¹ • toAuto g := by
  unfold toAuto leftMk
  rw [mul_inv_rev]
  rfl

lemma toAuto_eq {g g' : G} :
    toAuto g = toAuto g' ↔ ∃ γ t, rat γ * split n F t * g' = g := by
  rw [toAuto, leftMk_eq]
  simp only [MonoidHom.mem_range, Prod.exists, ratSplit_apply, eq_mul_inv_iff_mul_eq]

lemma toAuto_rat_mul (γ : MGL n F) (g : G) :
    toAuto (rat γ * g) = toAuto g :=
  toAuto_eq.mpr ⟨γ, 1, by rw [map_one, mul_one]⟩

lemma toAuto_split_mul (t : Multiplicative ℝ) (g : G) :
    toAuto (split n F t * g) = toAuto g :=
  toAuto_eq.mpr ⟨1, t, by rw [map_one, one_mul]⟩

lemma isOpenQuotientMap_toAuto : IsOpenQuotientMap (toAuto (n := n) (F := F)) :=
  QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap

lemma continuous_toAuto : Continuous (toAuto (n := n) (F := F)) :=
  isOpenQuotientMap_toAuto.continuous

lemma measurable_toAuto : Measurable (toAuto (n := n) (F := F)) :=
  QuotientGroup.measurable_coe.comp measurable_inv

lemma measurePreserving_toAuto :
    MeasurePreserving toAuto (autoMeasure n F) (spaceMeasure n F) :=
  ⟨measurable_toAuto, rfl⟩

end OAI.NumberTheory.Langlands.MGL
