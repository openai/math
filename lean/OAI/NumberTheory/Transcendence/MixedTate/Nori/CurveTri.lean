module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.ProbeCover
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurvePD
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.TriSystem
import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Three-step diagrams of curves -/

@[expose] public section
noncomputable section

open Function Module Matrix AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open SFT Cell Groups

variable {m n k : Type} [DecidableEq m] [Fintype m]
  [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

abbrev qmat {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (a : Basis m ℚ M) (b : Basis n ℚ N)
    (f : M →ₗ[ℚ] N) :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b f

abbrev scalarBasis : Basis Unit ℚ ℚ := Basis.singleton Unit ℚ

omit [DecidableEq n] in
lemma frame_qvec [HBFinite] {Z : Cell (SchFT qbar)} {i} (r : Z.Frames qbarMap i n) (x) :
    r.b.toQVec x =
      (Z.castBasis qfiber i ℚ ℂ r.b).equivFun (Z.castB qfiber i ℚ ℂ x) :=
  funext fun j => (castBasis_repr Z qfiber i ℚ ℂ r.b x j).symm

section Boundary

variable [HBFinite] {I : Type} [Finite I] {X : SchFT qbar} {d : I → sections X}

private lemma fixed_mark (g : Gauge qbarMap) (x) :
    g.toBaseGauge.actB (single (markObj (Sp qbar) I)) 0 x = x := by
  apply (markB qfiber ℂ I).injective
  funext i
  apply (unitB qfiber ℂ).injective
  rw [← pull_markIn, ← pull_markIn, ← g.toBaseGauge.actB_pull]
  exact LinearMap.congr_fun g.toBaseGauge.actB_unit _

lemma fixed_markδ (g : Gauge qbarMap) (r : ROne (X.markCell d) n) (f) :
    (r.nsys.T g).val *ᵥ r.b.toQVec (markδ qfiber ℚ (markMap d) f) =
      r.b.toQVec (markδ qfiber ℚ (markMap d) f) := by
  rw [Frames.nsys_T, Gauge.val_gl, ← g.toBaseGauge.matrix_actB]
  rw [frame_qvec, LinearMap.toMatrix_mulVec_equivFun, markδ, LinearMap.comp_apply,
    castB_apply, ← δS_postS, g.toBaseGauge.actB_δ, fixed_mark]

abbrev column {M : Type} [AddCommGroup M] [Module ℚ M] (x : M) : ℚ →ₗ[ℚ] M :=
  LinearMap.toSpanSingleton ℚ M x

omit [HBFinite] [DecidableEq m] in
lemma qmat_column {M : Type} [AddCommGroup M] [Module ℚ M] (a : Basis m ℚ M)
    (x : M) (i j) :
    qmat scalarBasis a (column x) i j = a.toQVec x i := by
  rw [qmat, LinearMap.toMatrixOver_apply, scalarBasis, Basis.singleton_apply, column,
    LinearMap.toSpanSingleton_apply, one_smul]
  rfl

lemma isHom_markδ [NGaugeJumps] (r : ROne (X.markCell d) n) (f) :
    (RSys.unit _ _).IsHom r.nsys
      (qmat scalarBasis r.b (column (markδ qfiber ℚ (markMap d) f))) := by
  refine (IsNoriSys.isHom_iff .unit r.isNoriSys_nsys).mpr ⟨GSys.rational_map _, fun g => ?_⟩
  rw [RSys.unit_T, Units.val_one, Matrix.mul_one]
  ext i j
  rw [qmat_column, Matrix.mul_apply]
  simp only [qmat_column]
  exact (congrFun (fixed_markδ g r f) i).symm

end Boundary

abbrev boundary {U : SchFT qbar} (u : Bool → sections U) :
    hmOne (U.markCell u) →ₗ[ℚ] Dual ℚ ℚ :=
  (column (deltaClass u)).dualMap

abbrev bdMat {U : SchFT qbar} {u : Bool → sections U} (r : ROne (U.markCell u) n) :=
  qmat r.b.dualBasis scalarBasis.dualBasis (boundary u)

section
variable {U : SchFT qbar} {u : Bool → sections U}

lemma isHom_bdMat [NGaugeJumps] [HBFinite] (r : ROne (U.markCell u) n) :
    r.nsys.dual.IsHom (RSys.unit _ _) (bdMat r) := by
  rw [← RSys.dual_unit, bdMat, boundary, qmat, Basis.toMatrixOver_dualMap]
  exact (isHom_markδ ..).dual

lemma exact_boundary (u : Bool → sections U) :
    Exact (pushOne (inCone (singleMap (markMap u)))) (boundary u) := by
  have h : Exact (column (deltaClass u)) (forgetB qfiber ℚ 1 (markMap u)) := by
    intro x
    rw [forget_eq_zero]
    exact exists_congr (fun _ => eq_comm)
  rw [LinearMap.exact_iff, boundary, pushOne, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← LinearMap.exact_iff.mp h]

lemma bdMat_apply (r : ROne (U.markCell u) n) (x : hmOne (U.markCell u)) :
    (bdMat r *ᵥ r.b.dualBasis.toQVec x) () = (x (deltaClass u) : ℂ) := by
  rw [bdMat, qmat, Basis.mulVec_toQVec, Basis.toQVec_eq, vecMap_apply,
    Basis.equivFun_apply, Basis.dualBasis_repr, boundary, LinearMap.dualMap_apply, scalarBasis,
    Basis.singleton_apply, column, LinearMap.toSpanSingleton_apply, one_smul]
  simp

lemma surjective_bdMat [PathConnectedSpace (U.pt qfiber)] (r : ROne (U.markCell u) n) :
    Surjective (bdMat r).mulVec := by
  obtain ⟨x,hx⟩ := Module.Projective.exists_dual_eq_one ℚ (delta_ne u)
  refine fun v => ⟨v () • r.b.dualBasis.toQVec x, ?_⟩
  funext i; cases i
  rw [mulVec_smul, Pi.smul_apply, bdMat_apply, hx, Rat.cast_one, smul_eq_mul, mul_one]

end

lemma cover_unit [CurveSlice] [Frames.Existence] [HBFinite] [NGaugeJumps] :
    ECover (RSys.unit _ _) := by
  obtain ⟨a⟩ : Nonempty Explorer := inferInstance
  have := a.good.conn
  exact (a.target.cover_mark (a.probe.frames ..)).epi (isHom_bdMat _) (surjective_bdMat _)

lemma NSys.betti_lineTwist (X : NSys n) (t : NSys Unit) :
    betti (X.lineTwist t) = X.betti.lineTwist t.betti := by
  refine RSys.ext ?_ rfl
  simp [betti]

section PD

open MonoidalCategory
variable [NGaugeJumps] [NTateTheory] [KunB] {X U : SchFT qbar}

lemma isHom_kunPull_n {A B : Cell (SchFT qbar)}
    {θ} (hθ : IsDiagonal (s := qbarMap) (X := X) (d := 1) θ)
    (f : A ⊗ B ⟶ Cell.pair X.diagOff) (a : ROne A m) (b : ROne B n) :
    a.nsys.dual.IsHom (b.nsys.lineTwist nTate)
      (qmat a.b.dualBasis b.b (TensorProduct.sliceL (kunPull θ f oneoneCurve))) := by
  rw [IsNoriSys.isHom_betti (.dual a.isNoriSys_nsys)
      (tensorClosed_isNoriSys.lineTwist b.isNoriSys_nsys isNoriSys_nTate),
    NSys.betti_dual, NSys.betti_lineTwist, betti_nTate,
    ← RSys.tateTwist_one, Frames.betti_nsys, Frames.betti_nsys]
  exact isHom_kunPull hθ.act f _ _ _

variable {I : Type} [Finite I] {d : I → sections X} {j : U ⟶ X}

lemma iso_cap [DiagPerfect] (h : IsCurveCap d j) (a : ROne (single U) m)
    (b : ROne (X.markCell d) n) :
    a.nsys.dual.Isomorphic (b.nsys.lineTwist nTate) := by
  obtain ⟨θ,hθ⟩ := h.compact.exists_isDiagonal
  exact (isHom_kunPull_n hθ (diagRel h.pair) a b).isomorphic
    ((LinearMap.bijective_toMatrixOver_mulVec ..).mpr (hθ.rel h.pair oneoneCurve))

lemma isHom_kernel_cap [DiagPerfect] [HBFinite] [Frames.Existence] (h : IsCurveCap d j)
    (a : ROne (single U) m)
    (x : hmOne (single U)) (hx : pushOne (singleMap j) x = 0) :
    nTate.IsHom a.nsys.dual (qmat scalarBasis a.b.dualBasis (column x)) := by
  obtain ⟨θ,hθ⟩ := h.compact.exists_isDiagonal
  let b := (X.markCell d).frames qbarMap 1
  let e := TensorProduct.sliceL (kunPull θ (diagRel h.pair) oneoneCurve)
  have eq : forgetB qfiber ℚ 1 (markMap d) (e x) = 0 := by
    have z := TensorProduct.sliceL_square (kun_diagRel_abs h.pair θ oneoneCurve).symm x
    change TensorProduct.sliceL _ (pushOne (singleMap j) x) = _ at z
    exact z.symm.trans (by rw [hx, map_zero])
  obtain ⟨f,hf⟩ := (exact_markδ_forgetB _ _ _ (e x)).mp eq
  apply (isHom_kunPull_n hθ (diagRel h.pair) a b).cancel_left
    ((LinearMap.injective_toMatrixOver_mulVec ..).mpr
      (hθ.rel h.pair oneoneCurve).bijective_sliceL.1)
  have k : e ∘ₗ column x = column (markδ qfiber ℚ (markMap d) f) := by
    rw [hf]; ext
    simp [column]
  unfold qmat
  rw [← LinearMap.toMatrixOver_comp, k]
  have z := (isHom_markδ b f).lineTwist nTate
  rw [RSys.unit_lineTwist] at z
  exact z

lemma cover_dualTwist [DiagPerfect] [HBFinite] [Frames.Existence]
    [CurveSlice] [QConnectivity] [QDimension] (h : IsCurveCap d j)
    {J : Type} [Finite J] {u : J → sections U} (inj : Injective u)
    (a : ROne (U.markCell u) m) : ECover (a.nsys.lineTwist nTate) := by
  obtain ⟨V,k,v,vcurve,qp,p,q⟩ := h.complement_pairs inj
  obtain ⟨θ,hθ⟩ := h.compact.exists_isDiagonal
  have := vcurve.conn; have := h.curve.conn
  let b := (V.markCell v).frames qbarMap 1
  exact (GoodTarget.cover_mark ⟨vcurve.smooth,qp,vcurve.conn⟩ b).iso
    ((isHom_kunPull_n hθ (diagMix q p) b a).isomorphic
      ((LinearMap.bijective_toMatrixOver_mulVec ..).mpr (perfect_diagMix q p hθ)))

end PD

abbrev pushMat {X Y : Cell (SchFT qbar)} (f : X ⟶ Y) (a : ROne X m) (b : ROne Y n) :=
  qmat a.b.dualBasis b.b.dualBasis (pushOne f)

section Tri

open ThreeStep
variable {X U : SchFT qbar} {u : Bool → sections U}

def curveTri (r : ROne (U.markCell u) n) (a : ROne (single U) m)
    (j : U ⟶ X) (b : ROne (single X) k) : TriDiagram n m k where
  inc := pushMat (inCone _) a r
  bd := bdMat r
  cap := pushMat (singleMap j) a b
  exact_inc := (LinearMap.exact_toMatrixOver_mulVec ..).mpr (exact_boundary _)

variable [NGaugeJumps] [NTateTheory] [KunB] [DiagPerfect] [HBFinite] [Frames.Existence]
  {I : Type} [Finite I] {d : I → sections X} {j : U ⟶ X}

lemma compatible_curve (r : ROne (U.markCell u) n) (a : ROne (single U) m)
    (h : IsCurveCap d j) (b : ROne (single X) k) :
    Compatible (curveTri r a j b) r.nsys.dual a.nsys.dual b.nsys.dual nTate where
  inc := isHom_pushOne ..
  bd := isHom_bdMat r
  cap := isHom_pushOne ..
  le := by
    refine (isHom_pushOne (singleMap j) a b).ker.defined.le_of_rat ?_
    intro v hv rat
    obtain ⟨x,rfl⟩ := a.b.dualBasis.exists_toQVec rat
    rw [LinearMap.mem_ker, mulVecLin_apply, Basis.mulVec_toQVec] at hv
    have hx := b.b.dualBasis.injective_toQVec (hv.trans (map_zero _).symm)
    apply Submodule.subset_span
    refine ⟨_, isHom_kernel_cap h a x hx, scalarBasis.toQVec 1, ?_⟩
    rw [qmat, Basis.mulVec_toQVec, column, LinearMap.toSpanSingleton_apply, one_smul]

end Tri

lemma good_Gm : GoodTarget (Gm qbar) where
  smooth := inferInstance
  qp := IsQuasiProjective.of_affine _
  conn := by
    let e := (Gm.anHomeomorph qfiber).symm
    exact e.surjective.pathConnectedSpace e.continuous

variable [NGaugeJumps] [NTateTheory] [Frames.Existence] [CurveSlice]

lemma cover_nTate : ECover nTate := by
  obtain ⟨a,e⟩ := NTateTheory.exists_frame
  exact e ▸ good_Gm.cover_single a

lemma cover_testSys [KunB] [DiagPerfect] [HBFinite] [QConnectivity] [QDimension]
    [CurveCaps] (a : Explorer) (r : ROne a.probe n) :
    ECover (ThreeStep.testSys r.nsys.dual nTate) := by
  have := a.target.qp
  obtain ⟨cap⟩ := CurveCaps.compactify a.good
  unfold ThreeStep.testSys
  rw [RSys.dual_dual]
  exact ((a.target.cover_mark r).sum cover_unit).sum ((cover_dualTwist cap.good a.inj r).sum cover_nTate)

end OAI.NumberTheory.Transcendence.MixedTate
