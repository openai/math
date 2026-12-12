module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Folio
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchMatch
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-!
# Frame sets

A simultaneous choice of frames over all embeddings of a field algebraic
over the rationals, with a common de Rham frame, gives a Folio by homology.
Use the theory of archimedean realizations and absolute Hodge transport.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Matrix Module
open Function (Injective Surjective Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups MumfordTate

section

variable {M N P : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup P] [Module ℚ P]
  {a b c : Type} [Fintype a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  (x : Basis a ℚ M) (y : Basis b ℚ N) (z : Basis c ℚ P)

/-- Matrix for homology from a rational cohomology operation. -/
def bm (f : N →ₗ[ℚ] M) : Matrix b a ℂ :=
  (LinearMap.toMatrixOver (algebraMap ℚ ℂ) y x f)ᵀ

lemma bm_id : bm y y LinearMap.id = 1 := by simp [bm]

lemma bm_comp (f : N →ₗ[ℚ] M) (g : P →ₗ[ℚ] N) :
    bm x z (f ∘ₗ g) = bm y z g * bm x y f := by
  rw [bm, LinearMap.toMatrixOver_comp _ _ y, transpose_mul]
  rfl

lemma bm_add (f g : N →ₗ[ℚ] M) :
    bm x y (f+g) = bm x y f + bm x y g := by simp [bm, LinearMap.toMatrixOver, Matrix.map_add]

lemma bij_bm {f : N →ₗ[ℚ] M} (h : Bijective f) : Bijective (bm x y f).mulVec :=
  have h' := (LinearMap.bijective_toMatrixOver_mulVec (algebraMap ℚ ℂ) y x f).mpr h
  ⟨minj_transpose.mpr h'.2, msurj_transpose.mpr h'.1⟩

lemma ses_bm {f : N →ₗ[ℚ] M} {g : P →ₗ[ℚ] N}
    (i : Injective g) (s : Surjective f) (h : Function.Exact g f) :
    SES (bm x y f) (bm y z g) :=
  SES.transpose ⟨(LinearMap.injective_toMatrixOver_mulVec ..).mpr i,
    (LinearMap.surjective_toMatrixOver_mulVec ..).mpr s,
    (LinearMap.exact_toMatrixOver_mulVec ..).mpr h⟩

end

variable {k : Type} [Field k] {X Y : Cell (SchFT k)} {i j d : ℤ}

structure Pack (X : Cell (SchFT k)) (i : ℤ) where
  n : FI
  r (s : k →+* ℂ) : X.Frames s i n
  common (s t : k →+* ℂ) : (r s).d = (r t).d

namespace Pack

variable (x : Pack X i) {s t : k →+* ℂ} {σ : GalC}

abbrev b (s) := (x.r s).b

abbrev co : Folio k := ⟨x.n, fun s => (x.r s).hsys⟩

abbrev obj := x.co.dual

def any [Cell.Frames.Existence] (X : Cell (SchFT k)) (i : ℤ) : Pack X i := by
  classical
  by_cases h : Nonempty (k →+* ℂ)
  · exact ⟨.of _, fun _ => .ofD _ (X.frames h.some i).d, fun _ _ => rfl⟩
  · exact ⟨.of Unit, fun s => (h ⟨s⟩).elim, fun s => (h ⟨s⟩).elim⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [ArchTheory]

lemma conjugate (o : Folio.Over s t σ) :
    HConjugate σ (x.obj.sys s) (x.obj.sys t) :=
  ((x.r s).hsys_conjugate (x.r t) .qbar_of_alg (RingHom.ext o) (x.common s t)).dual

theorem absolute [HComparisonTheorem] (y : Pack Y j) : x.obj.Absolute y.obj := by
  intro s t σ o f h
  obtain ⟨hr, hm⟩ := RSys.isInvariant_iff_group.mp h.isInvariant_vec
  have p := ((x.conjugate o).dual.tens (y.conjugate o)).transport.vector hr hm
  extract_lets w at p
  let g : Matrix y.n x.n ℂ := Matrix.of fun j i => w (i, j)
  have e : g.vec = w := rfl
  rw [← e] at p
  obtain ⟨r, m, h, -⟩ := p
  rw [RSys.P_mulVec_vec, RSys.P_mulVec_vec, twist_vec, vec_inj] at h
  exact ⟨g, RSys.isInvariant_vec_iff.mp (RSys.isInvariant_iff_group.mpr ⟨r, m⟩), h⟩

theorem fresh : x.obj.Fresh := by
  have ex (s) : (x.r s).hsys.Exhausts id := ((x.r s).hsys_hasMHS .qbar_of_alg).isMHS.exhausts
  refine ⟨fun s => (ex s).dual, fun {s t σ} o a => ?_⟩
  change twistSub σ ((x.r s).hsys.dual.FdR id a) = (x.r t).hsys.dual.FdR id a
  have e : (x.r s).FD = (x.r t).FD := by funext p; rw [Cell.Frames.FD, x.common s t]; rfl
  rw [(ex s).dual_FdR, (ex t).dual_FdR, twistSub_dotPerp, Cell.Frames.hsys_FdR, Cell.Frames.hsys_FdR,
    twistSub_vecSpan, e, show σ.toRingHom.comp s = t from RingHom.ext o]

def pullCo (y : Pack Y i) (f : X ⟶ Y) : y.co ⟶ x.co :=
  ⟨fun s => Cell.pullMat s f (y.b s) (x.b s),
    fun s => (archRule_natural qbar).pull .qbar_of_alg _ _ _,
    fun {s t σ} o => by
      dsimp only [co, b, Cell.Frames.hsys, Cell.Frames.arch]
      rw [FrameRule.dR_pull, FrameRule.dR_pull, x.common s t, y.common s t]
      ext i j
      exact o _⟩

/-- Covariant pull operation on homology. -/
def pull (y : Pack Y i) (f : X ⟶ Y) : x.obj ⟶ y.obj :=
  Folio.dualMap (pullCo x y f)

lemma pull_b (y : Pack Y i) (f : X ⟶ Y) (s) :
    (pull x y f).b s = bm (x.b s) (y.b s) (Cell.pullB (Sp.pt s) ℚ i f) := rfl

lemma pull_iso (y : Pack Y i) (f : X ⟶ Y)
    (h : ∀s : k →+* ℂ, Bijective (Cell.pullB (Sp.pt s) ℚ i f)) :
    IsIso (pull x y f) :=
  (Folio.isIso_iff _).mpr fun s => bij_bm _ _ (h s)

instance (y : Pack Y i) (e : X ≅ Y) : IsIso (pull x y e.hom) :=
  pull_iso _ _ _ fun s => (Cell.pullBIso (Sp.pt s) ℚ i e).bijective

def iso (y : Pack Y i) (e : X ≅ Y) : x.obj ≅ y.obj :=
  asIso (pull x y e.hom)

/-- Comparison with any frames at one embedding. -/
lemma single_iso {n : Type} [DecidableEq n] [Fintype n]
    (e : X ≅ Y) (r : Y.Frames s i n) :
    (x.obj.sys s).Isomorphic r.hsys.dual :=
  RSys.Isomorphic.dual (RSys.Isomorphic.symm ⟨_,
    (archRule_natural qbar).pull .qbar_of_alg e.hom r (x.r s),
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (Cell.pullBIso (Sp.pt s) ℚ i e).bijective⟩)

def shiftCo (y : Pack (X.shift d) j) (h : d+i=j) : y.co ⟶ x.co :=
  ⟨fun s => Cell.shiftMat s h (y.b s) (x.b s),
    fun s => (archRule_natural qbar).shift .qbar_of_alg _ _ _,
    fun {s t σ} o => by
      dsimp only [co, b, Cell.Frames.hsys, Cell.Frames.arch]
      rw [FrameRule.dR_shift, FrameRule.dR_shift, x.common s t, y.common s t]
      ext i j
      exact o _⟩

instance (y : Pack (X.shift d) j) (h : d+i=j) : IsIso (shiftCo x y h) :=
  (Folio.isIso_iff _).mpr fun s =>
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (X.shiftB (Sp.pt s) ℚ h).bijective

def shift (y : Pack (X.shift d) j) (h : d+i=j) : x.obj ≅ y.obj :=
  asIso (Folio.dualMap (shiftCo x y h))

def crossCo (y : Pack Y j) (z : Pack (X ⊗ Y) d) (h : i+j=d) : x.co.tens y.co ⟶ z.co :=
  ⟨fun s => Cell.crossMat s h (x.b s) (y.b s) (z.b s),
    fun s => (archRule_natural qbar).cross .qbar_of_alg _ _ _ _,
    fun {s t σ} o => by
      dsimp only [Folio.tens, co, b, Cell.Frames.hsys, Cell.Frames.arch]
      rw [FrameRule.dR_cross, FrameRule.dR_cross, x.common s t, y.common s t, z.common s t]
      ext i j
      exact o _⟩

def cross (y : Pack Y j) (z : Pack (X ⊗ Y) d) (h : i+j=d) :
    z.obj ⟶ x.obj.tens y.obj :=
  Folio.dualMap (crossCo x y z h)

lemma cross_b (y : Pack Y j) (z : Pack (X ⊗ Y) d) (h : i+j=d) (s) :
    (cross x y z h).b s = bm (z.b s) ((x.b s).tensorProduct (y.b s))
      (TensorProduct.lift (Cell.crossB (Sp.pt s) ℚ h)) := rfl

end Pack

/-- Family constantly the tensor unit. -/
abbrev folioUnit (k : Type) [Field k] : Folio k :=
  ⟨.of Unit, fun _ => RSys.unit ..⟩

namespace Folio

variable {n : FI} {U V : (k →+* ℂ) → HSys n}

def congr (h : ∀s, U s = V s) : mk n U ≅ mk n V := eqToIso (by rw [funext h])

lemma congr_b (h : ∀s, U s = V s) (s) : (congr h).hom.b s = 1 := by
  obtain rfl := funext h
  rfl

end Folio

namespace Pack

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [ArchTheory]

abbrev unit (k : Type) [Field k] : Pack (𝟙_ (Cell (SchFT k))) 0 where
  n := .of Unit
  r s := Cell.unitFrames s
  common s t := by ext; rw [Cell.unitFrames_d_apply, Cell.unitFrames_d_apply]

def unitIso : (unit k).obj ≅ folioUnit k :=
  Folio.congr fun s => by
    change ((archRule qbar).obj (Cell.unitFrames s)).dual = _
    rw [(archRule_natural qbar).obj_unit .qbar_of_alg, RSys.dual_unit]

lemma unitIso_b (s : k →+* ℂ) : unitIso.hom.b s = 1 := Folio.congr_b ..

end Pack

end OAI.NumberTheory.Transcendence.MixedTate.MT
