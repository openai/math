module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Grading
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity
public import OAI.Analysis.MatrixNorm.InversePair

/-!
# GL action on pads

Wire convention. The elementary upper shear maps labels by a lower
shear (rounded and wrapped; minus sign). General GL needn't explicitly
act on labels, only on the pad states.

Public API with assembly node `Microstates.GLAction`; for construction/proof guide
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Microstates

open OAI.Analysis.MatrixNorm

open CAT Circuit Matrix Filter
open scoped Topology

variable (d : Microstates)

/-- Concrete permutation realizing action of an upper unipotent shear. -/
def upGate (n : ℕ) {ι κ : Type} [Fintype ι]
    (F : Matrix ι κ ℂ) : Equiv.Perm (Board n (ι ⊕ κ)) :=
  let e := (ComplexDigits.binary (n+n) ι κ).toEquiv
  e.trans ((shear (ComplexDigits.round Fᵀ)).trans e.symm)

/-- Action data for the assembly interface. -/
structure GLData [StateSpace.Facts] [Ready] where
  act {ι κ : Type} [Finite ι] [Finite κ] : Matrix ι κ ℂ → d.Pad κ → d.Pad ι
  one {ι : Type} [Finite ι] [DecidableEq ι] (x : d.Pad ι) :
    act (1 : Matrix ι ι ℂ) x = x
  mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ}
      {C : Matrix κ μ ℂ} {C' : Matrix μ κ ℂ} (hA : InversePair A A') (hC : InversePair C C')
      (x : d.Pad μ) :
    act (A * C) x = act A (act C x)
  pmat {ι κ : Type} [Finite ι] [Finite κ] [DecidableEq ι] (e : ι ≃ κ) (x : d.Pad ι) :
    act (e.pmat ℂ) x = d.reindex e x
  isometry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') :
    Isometry (act A)
  wMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') :
    WMap (act A)
  continuousAt {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} (hA : InversePair A A') (x : d.Pad κ) :
    ContinuousAt (fun p => act p.1 p.2) (A, x)
  tensor {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}
      (hA : InversePair A A') (hC : InversePair C C') (x : d.Pad κ) (y : d.Pad ν) :
    act (fromBlocks A 0 0 C) (d.tensor x y) = d.tensor (act A x) (act C y)
  splitGrade {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
      {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ} {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}
      (hA : InversePair A A') (hC : InversePair C C') (z : d.Pad (κ ⊕ ν)) :
    d.splitGrade (act (fromBlocks A 0 0 C) z) =
      (act A (d.splitGrade z).1, act C (d.splitGrade z).2)
  upper {ι κ : Type} [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
      (F : Matrix ι κ ℂ) {f : d.Series (ι ⊕ κ)} {x : d.Pad (ι ⊕ κ)}
      (hx : Realizes f x) :
    Realizes (fun n => run (upGate n F) (f n)) (act (fromBlocks 1 F 0 1) x)

/-- Assembly interface. -/
class GLAction : Prop where
  exists_data [StateSpace.Facts] [Ready] (d : Microstates) : Nonempty d.GLData

variable [StateSpace.Facts] [Ready] {ι κ μ ν : Type}

open Classical in
/-- Action of a wire matrix, specified when invertible.
See below for its properties (with `[Microstates.GLAction]`). -/
def gl [Finite ι] [Finite κ] (A : Matrix ι κ ℂ) (x : d.Pad κ) : d.Pad ι :=
  if h : Nonempty d.GLData then h.some.act A x else Classical.ofNonempty

variable [GLAction]

lemma gl_eq [Finite ι] [Finite κ] :
    (d.gl : Matrix ι κ ℂ → d.Pad κ → d.Pad ι) = (GLAction.exists_data d).some.act := by
  funext A x
  exact dite_eq_left (GLAction.exists_data d)

lemma gl_pmat [Finite ι] [Finite κ] [DecidableEq ι] (e : ι ≃ κ) (x : d.Pad ι) :
    d.gl (e.pmat ℂ) x = d.reindex e x := by
  rw [gl_eq, GLData.pmat]

lemma gl_one [Finite ι] [DecidableEq ι] (x : d.Pad ι) :
    d.gl (1 : Matrix ι ι ℂ) x = x := by
  rw [gl_eq, GLData.one]

lemma Realizes.gl_upper {d : Microstates} [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    {f : d.Series (ι ⊕ κ)} {x : d.Pad (ι ⊕ κ)} (hx : Realizes f x) (F : Matrix ι κ ℂ) :
    Realizes (fun n => run (upGate n F) (f n)) (d.gl (fromBlocks 1 F 0 1) x) := by
  rw [gl_eq]
  exact GLData.upper _ F hx

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
  {A : Matrix ι κ ℂ} {A' : Matrix κ ι ℂ}
  {C : Matrix μ ν ℂ} {C' : Matrix ν μ ℂ}

lemma gl_mul {B : Matrix κ μ ℂ} {B' : Matrix μ κ ℂ}
    (hA : InversePair A A') (hB : InversePair B B') (x : d.Pad μ) :
    d.gl (A * B) x = d.gl A (d.gl B x) := by
  simp only [gl_eq]
  exact GLData.mul _ hA hB x

lemma isometry_gl (hA : InversePair A A') : Isometry (d.gl A) := by
  rw [gl_eq]
  exact GLData.isometry _ hA

lemma dist_gl (hA : InversePair A A') (x y : d.Pad κ) :
    dist (d.gl A x) (d.gl A y) = dist x y :=
  (d.isometry_gl hA).dist_eq ..

lemma wMap_gl (hA : InversePair A A') : WMap (d.gl A) := by
  rw [gl_eq]
  exact GLData.wMap _ hA

lemma continuousAt_gl (hA : InversePair A A') (x : d.Pad κ) :
    ContinuousAt (fun p => d.gl p.1 p.2) (A, x) := by
  rw [gl_eq]
  exact GLData.continuousAt _ hA x

lemma gl_tensor (hA : InversePair A A') (hC : InversePair C C') (x : d.Pad κ) (y : d.Pad ν) :
    d.gl (fromBlocks A 0 0 C) (d.tensor x y) = d.tensor (d.gl A x) (d.gl C y) := by
  simp only [gl_eq]
  exact GLData.tensor _ hA hC x y

lemma splitGrade_gl (hA : InversePair A A') (hC : InversePair C C') (z : d.Pad (κ ⊕ ν)) :
    d.splitGrade (d.gl (fromBlocks A 0 0 C) z) =
      (d.gl A (d.splitGrade z).1, d.gl C (d.splitGrade z).2) := by
  simp only [gl_eq]
  exact GLData.splitGrade _ hA hC z

lemma gl_gl (hA : InversePair A A') (x : d.Pad ι) : d.gl A (d.gl A' x) = x := by
  rw [← gl_mul _ hA hA.symm, hA.right, gl_one]

lemma bijective_gl (hA : InversePair A A') : Function.Bijective (d.gl A) :=
  ⟨(d.isometry_gl hA).injective, fun x => ⟨_, d.gl_gl hA x⟩⟩

lemma tendsto_gl (hA : InversePair A A') {T : Type*} {l : Filter T}
    {F : T → Matrix ι κ ℂ} {f : T → d.Pad κ} {x : d.Pad κ}
    (hF : Tendsto F l (𝓝 A)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun t => d.gl (F t) (f t)) l (𝓝 (d.gl A x)) :=
  (d.continuousAt_gl hA x).tendsto.comp (hF.prodMk_nhds hf)

omit [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν] in
lemma gl_submatrix [Finite μ] [Finite ν] (hA : InversePair A A')
    (e : μ ≃ ι) (f : ν ≃ κ) (x : d.Pad ν) :
    d.gl (A.submatrix e f) x = d.reindex e.symm (d.gl A (d.reindex f x)) := by
  classical
  let := Fintype.ofFinite μ
  let := Fintype.ofFinite ν
  have E : A.submatrix e f = e.symm.pmat ℂ * (A * f.pmat ℂ) := by
    rw [Equiv.mul_pmat, Equiv.pmat_mul]
    rfl
  rw [E, gl_mul _ (.pmat _) (hA.mul (.pmat _)), gl_mul _ hA (.pmat _), gl_pmat, gl_pmat]

omit [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν] in
lemma gl_reindex [Finite μ] [Finite ν] (hA : InversePair A A')
    (e : ι ≃ μ) (f : κ ≃ ν) (x : d.Pad ν) :
    d.gl (Matrix.reindex e f A) x = d.reindex e (d.gl A (d.reindex f.symm x)) :=
  d.gl_submatrix hA e.symm f.symm x

end OAI.NumberTheory.Transcendence.Schanuel.Microstates
