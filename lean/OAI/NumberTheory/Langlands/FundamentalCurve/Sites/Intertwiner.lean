module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# Full faithfulness at universal transports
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


/-- Transport a rectangular matrix by a pair of frames. -/
def carryMat (a : FrameGL ι) (b : FrameGL j) (m : Matrix j ι ℂ) : Matrix j ι ℂ :=
  b.val * m * (a⁻¹).val

theorem carryMat_eq (a : FrameGL ι) (b : FrameGL j) (m n : Matrix j ι ℂ) :
    carryMat a b m = n ↔ n * a.val = b.val * m := by
  constructor
  · rintro rfl
    rw [carryMat, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [carryMat, ← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

@[simp]
theorem carryMat_one (m : Matrix j ι ℂ) : carryMat 1 1 m = m := by simp [carryMat]

theorem carryMat_mul (a a' : FrameGL ι) (b b' : FrameGL j) (m : Matrix j ι ℂ) :
    carryMat (a*a') (b*b') m = carryMat a b (carryMat a' b' m) := by
  simp [carryMat, Matrix.mul_assoc]

theorem carryMat_continuous {α : Type*} [TopologicalSpace α]
    {a : α → FrameGL ι} {b : α → FrameGL j} {m : α → Matrix j ι ℂ}
    (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Continuous (fun x => carryMat (a x) (b x) (m x)) :=
  ((Units.continuous_val.comp hb).matrix_mul hm).matrix_mul
    (Units.continuous_val.comp ha.inv)

namespace SheetRep

variable (V : SheetRep σ ι) (W : SheetRep σ j)


def matrixAct : ActOn G (S → Matrix j ι ℂ) where
  ap g m t :=
    let s := (σ g)⁻¹ t
    carryMat (V.mat g s) (W.mat g s) (m s)
  ap_one m := by funext t; simp
  ap_mul _ _ _ := by funext t; simp [carryMat_mul]
  continuous := by
    apply continuous_pi; intro t
    have lc : IsLocallyConstant (fun p : G × (S → Matrix j ι ℂ) => (σ p.1)⁻¹ t) :=
      (locallyDiscrete (σ.continuous.comp continuous_fst)).comp (fun k => k⁻¹ t)
    exact carryMat_continuous
      (continuous_read (V.mat.continuous.comp continuous_fst) lc)
      (continuous_read (W.mat.continuous.comp continuous_fst) lc)
      (continuous_read continuous_snd lc)

theorem matrixAct_eq (g : G) (m n) :
    (V.matrixAct W).ap g m = n ↔
      ∀ s, n (σ g s) * (V.mat g s).val = (W.mat g s).val * m s := by
  rw [funext_iff, (EquivLike.surjective (σ g)).forall]
  simp [matrixAct, carryMat_eq]

@[simp]
theorem hom_val {V W} {m : S → Matrix j ι ℂ} (h : Intertwines (σ := σ) V W m)
    (L : TransLaw D G) (X) (x) : (h.hom L).val X x = m := rfl

-- hom preserves identities and composition definitionally.

end SheetRep

attribute [local instance] metriz_matrix


namespace Universal

variable [Finite S] {L : TransLaw D G} {V : SheetRep σ ι} {W : SheetRep σ j}

/-- All morphisms are given by intertwining matrices on sheets. -/
theorem bundle_read (u : Universal L) (a : (V.bundle L).Hom (W.bundle L)) :
    ∃! m, ∃ h : V.Intertwines W m, h.hom L = a := by
  let q : L.Section (V.matrixAct W) := {
    val := a.val
    natural f x := (V.matrixAct_eq W ..).mpr (a.natural f x) }
  obtain ⟨m,⟨hm,he⟩,-⟩ := u.fixed _ q
  have h : V.Intertwines W m := fun g => (V.matrixAct_eq W ..).mp (hm g)
  refine ⟨m, ⟨h, SheetBundle.Hom.ext ?_⟩, ?_⟩
  · funext X
    exact ContinuousMap.ext fun x => (he X x).symm
  rintro n ⟨hn,en⟩
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  exact (congrArg (fun b => b.val X x) en).trans (he X x)


theorem gauge_read (u : Universal L) {W : SheetRep σ ι}
    (a : (V.bundle L).Gauge (W.bundle L)) :
    ∃! m, ∃ h : V.Gauges W m, h.gauge L = a := by
  obtain ⟨v,⟨hv,ev⟩,-⟩ := u.bundle_read a.hom
  obtain ⟨X,⟨x⟩⟩ := u.hasTest
  have val Y y s : v s = (a.val Y y s).val :=
    congrArg (fun b => b.val Y y s) ev
  have h : V.Gauges W (a.val X x) := by
    intro g s
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← val, ← val]
    exact hv g s
  refine ⟨_, ⟨h, SheetBundle.Gauge.ext ?_⟩, ?_⟩
  · funext Y
    exact ContinuousMap.ext fun y => funext fun s =>
      Units.ext ((val X x s).symm.trans (val Y y s))
  rintro m ⟨hm,e⟩
  exact congrArg (fun b => b.val X x) e

end Universal

/-- Inflating along a surjection is fully faithful (in matrix coordinates). -/
theorem SheetRep.pull_intertwines_iff {φ : H →ₜ* G} (surj : Function.Surjective φ)
    (V : SheetRep σ ι) (W : SheetRep σ j) (m) :
    (V.pull φ).Intertwines (W.pull φ) m ↔ V.Intertwines W m :=
  (@Function.Surjective.forall _ _ _ surj
    (fun g => ∀ s, m (σ g s) * (V.mat g s).val = (W.mat g s).val * m s)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
