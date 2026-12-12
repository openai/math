module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalTensorOperations
public import OAI.NumberTheory.Transcendence.Shared.MatOp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Ring.Units
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Field

/-!
# Connections and comparison derivatives

Glass analyticity, uniqueness and compatibility with all operations.
Uses/adapts in particular OAI.NumberTheory.Transcendence.IteratedPeriods disk tests and calculus.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix KaehlerDifferential OAI.NumberTheory.Transcendence.IteratedPeriods Filter _root_.Topology
open scoped Kronecker

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

public lemma Plot.detect {u : Ω[H.A⁄ℚ]} (h : ∀ g : Plot H, g.hit u = 0) : u = 0 := by
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FormallySmooth ℚ H.A := .comp ℚ H.E H.A
  apply (Module.forall_dual_apply_eq_zero_iff H.A u).mp
  intro l
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_forall_complexPoint_eq_zero (K := H.E)
  intro x
  obtain ⟨s, rfl⟩ := (Sol.equivAlgHom.surjective.comp H.surjective) x
  let t : Tang s := (H.eval s).toSemilinearMap.comp l
  obtain ⟨g, -, e⟩ := t.exists_plot
  exact (e u).symm.trans (h g)

@[expose] public def Hall.absPoint (H : Hall) (s : H.Mark) : H.A →ₐ[ℚ] ℂ :=
  ⟨H.eval s, DFunLike.congr_fun (Subsingleton.elim
    ((H.eval s).comp (algebraMap ℚ H.A)) (algebraMap ℚ ℂ))⟩

namespace Panel

variable {X : Panel p H n} {ω : Matrix n n Ω[H.A⁄ℚ]}
  {Y : Panel p H m} {ν : Matrix m m Ω[H.A⁄ℚ]}

omit [DecidableEq n] in
private theorem tt {δ : Ω[H.A⁄ℚ] →+ ℂ} (P : Matrix n n ℂ) (i j : n) :
    - ((-ωᵀ).map δ * Pᵀ) i j = (P * ω.map δ) j i := by
  have e : (-ωᵀ).map δ = -(ω.map δ)ᵀ := Matrix.ext fun _ _ => map_neg δ _
  rw [e, Matrix.neg_mul, ← transpose_mul, neg_apply, neg_neg]
  rfl

private theorem portraitT :
    X.Fits ω ↔
      IsHorizontalOnDisks H.absPoint (fun s => (X.P s).valᵀ) (-ωᵀ) := by
  constructor
  · intro h γ t ht he i j
    let g : Plot H := ⟨t, ht, fun a =>
      (γ.analytic a).congr (he.mono fun _ e => DFunLike.congr_fun e.symm a)⟩
    have hit (u) : γ.contractDifferential u = g.hit u := by
      have hd (a) := ((g.der a).unique ((γ.hasDerivAt_contractDifferential a).congr_of_eventuallyEq
        (he.mono fun _ e => DFunLike.congr_fun e a))).symm
      -- term induction à la AnalyticDisk.contractDifferential_map
      have uin : u ∈ Submodule.span H.A (Set.range (D ℚ H.A)) := by
        rw [span_range_derivation]; trivial
      induction uin using Submodule.span_induction with
      | mem _ h => obtain ⟨a,rfl⟩ := h; exact hd a
      | zero => rw [map_zero,map_zero]
      | add _ _ _ _ e₁ e₂ => rw [map_add,map_add,e₁,e₂]
      | smul a _ _ e =>
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, e]
        exact congrArg (· • _) (DFunLike.congr_fun he.self_of_nhds.symm a)
    refine (h g j i).congr_deriv ?_
    rw [show ω.map g.hit = ω.map γ.contractDifferential from Matrix.ext fun _ _ => (hit _).symm]
    exact (tt (δ := γ.contractDifferential.toAddMonoidHom) ..).symm
  · intro h g i j
    exact (h g.disk g.pt g.cont (Eventually.of_forall fun _ => rfl) j i).congr_deriv
      (tt (δ := g.hit.toAddMonoidHom) ..)

public theorem fits_iff_portrait :
    X.Fits ω ↔ IsHorizontalOnDisks H.absPoint (fun s => ((X.P s)⁻¹).val) ω := by
  rw [portraitT]
  constructor
  · intro h
    have := IsHorizontalOnDisks.dual (fun s => (glDual (X.P s))⁻¹) h
    simp only [inv_inv, glDual_val, transpose_transpose, transpose_neg, neg_neg] at this
    exact this
  · intro h
    have := IsHorizontalOnDisks.dual (fun s => (X.P s)⁻¹) h
    simp only [inv_inv] at this
    exact this

public section
open OAI.NumberTheory.Transcendence.IteratedPeriods (tensorConnection)
open OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials (leftMulDifferentials rightMulDifferentials)

theorem Fits.sum (h : X.Fits ω) (k : Y.Fits ν) :
    (X.sum Y).Fits (fromBlocks ω 0 0 ν) := by
  rw [fits_iff_portrait] at h k ⊢
  simp only [Panel.sum_P, glSum_inv_val]
  exact h.sum k

theorem Fits.tensor (h : X.Fits ω) (k : Y.Fits ν) :
    (X.tensor Y).Fits (tensorConnection ω ν) := by
  rw [fits_iff_portrait] at h k ⊢
  simp only [Panel.tensor_P, glTens_inv_val]
  exact h.tens k

theorem Fits.dual (h : X.Fits ω) : X.dual.Fits (-ωᵀ) := by
  rw [portraitT] at h
  rw [fits_iff_portrait]
  simp only [Panel.dual_P, glDual_inv_val]
  exact h

theorem Fits.powers (i) : (Panel.powers p H n i).Fits 0 := by
  rw [fits_iff_portrait]
  simp only [Panel.powers_P]
  exact IsHorizontalOnDisks.const _

lemma Map.inv_comm (f : X.Map Y) (s) :
    ((Y.P s)⁻¹).val * f.β.map (algebraMap ℚ ℂ) =
      f.dR.map (H.eval s) * ((X.P s)⁻¹).val :=
  (msq_inv (f.comm s).symm).symm

theorem Fits.mono (h : Y.Fits ν) (f : X.Map Y) (G : Matrix n m H.A) (e : G * f.dR = 1) :
    X.Fits (rightMulDifferentials (leftMulDifferentials G ν - G.map (D ℚ H.A)) f.dR) := by
  rw [fits_iff_portrait] at h ⊢
  exact h.mono _ _ _ e f.inv_comm

theorem Fits.epi (h : X.Fits ω) (f : X.Map Y) (G : Matrix n m H.A) (e : f.dR * G = 1) :
    Y.Fits (rightMulDifferentials (leftMulDifferentials f.dR ω - f.dR.map (D ℚ H.A)) G) := by
  rw [fits_iff_portrait] at h ⊢
  exact h.epi (fun _ => Units.isUnit _) (fun _ => Units.isUnit _) _ _ _ e f.inv_comm

lemma Fits.jet (h : X.Fits ω) (g : Plot H) :
    HasMatrixDerivAtZero (fun z => (X.P (g.pt z)).val)
      ((X.P (g.pt 0)).val * ω.map g.hit) := h g

theorem Fits.unique (h : X.Fits ω) {ω'} (k : X.Fits ω') : ω = ω' := by
  ext i j
  apply sub_eq_zero.mp
  apply Plot.detect
  intro g
  rw [map_sub, sub_eq_zero]
  have d := (h.jet g).unique (k.jet g) (Eventually.of_forall fun _ => rfl)
  exact congrArg (fun A => A i j) ((X.P _).mul_right_inj.mp d)

lemma Fits.conn (h : X.Fits ω) : X.conn = ω :=
  Fits.unique (Classical.epsilon_spec ⟨_, h⟩) h

section
open scoped Matrix.Norms.Operator

lemma Fits.hasDerivAt (h : X.Fits ω) (g : Plot H) :
    HasDerivAt (fun z => (X.P (g.pt z)).val) ((X.P (g.pt 0)).val * ω.map g.hit) 0 :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h g i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {g : E → H.Mark} {x : E}

theorem Fits.analyticAt (h : X.Fits ω) (hg : Glass g x) :
    AnalyticAt ℂ (fun z => (X.P (g z)).val) x :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs.analytic
    (hg.eventually.mono fun _ hy v => (h.hasDerivAt (hy.slice v)).differentiableAt)

theorem Fits.analyticAt_inv (h : X.Fits ω) (hg : Glass g x) :
    AnalyticAt ℂ (fun z => ((X.P (g z))⁻¹).val) x := by
  simpa using (h.analyticAt hg).op_inv (X.P _).isUnit

lemma Sound.analyticAt (h : X.Sound) (hg : Glass g x) :
    AnalyticAt ℂ (fun z => (X.P (g z)).val) x :=
  h.conn.analyticAt hg

lemma Sound.analyticAt_inv (h : X.Sound) (hg : Glass g x) :
    AnalyticAt ℂ (fun z => ((X.P (g z))⁻¹).val) x :=
  h.conn.analyticAt_inv hg

-- Cf GeometricPeriods.GermGeometry.FlagTests.
lemma Fits.fderiv (h : X.Fits ω) (hg : Glass g x) (v : E) :
    fderiv ℂ (fun z => (X.P (g z)).val) x v =
      (X.P (g x)).val * ω.map (hg.tangentAt rfl v) := by
  refine ((hg.slice_deriv v (k := fun s => (X.P s).val)
    (h.analyticAt hg).differentiableAt).unique (h.hasDerivAt _)).trans ?_
  rw [congrArg X.P (hg.slice_zero v),
    show ω.map (hg.tangentAt rfl v) = ω.map (hg.slice v).hit from
      Matrix.ext fun _ _ => hg.tangentAt_apply ..]

lemma Fits.cont (h : X.Fits ω) : Continuous X.P := by
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨_, t, _, c, e⟩ := exists_portal s
  have ec := c.target
  rw [e] at ec
  exact ((h.analyticAt c.glass).continuousAt.comp
    (continuous_view t).continuousAt).congr (ec.mono fun _ e =>
      congrArg (fun s => (X.P s).val) e)

end

/-! ## Contraction calculus -/

section

variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] {x : A →+* B}
  {a b c : Type} [Fintype b]
  (v : Ω[A⁄ℚ] →ₛₗ[x] B)

lemma map_lmul (M : Matrix a b A) (θ : Matrix b c Ω[A⁄ℚ]) :
    (leftMulDifferentials M θ).map v = M.map x * θ.map v := by
  ext; simp [leftMulDifferentials, mul_apply]

lemma map_rmul (θ : Matrix a b Ω[A⁄ℚ]) (M : Matrix b c A) :
    (rightMulDifferentials θ M).map v = θ.map v * M.map x := by
  ext; simp [rightMulDifferentials, mul_apply, mul_comm]

lemma map_add_forms (α β : Matrix a c Ω[A⁄ℚ]) :
    (α + β).map v = α.map v + β.map v := Matrix.ext fun _ _ => _root_.map_add v _ _

lemma map_tensorForm [DecidableEq a] [DecidableEq c] (θ : Matrix a a Ω[A⁄ℚ])
    (ξ : Matrix c c Ω[A⁄ℚ]) :
    (tensorConnection θ ξ).map v = θ.map v ⊗ₖ 1 + 1 ⊗ₖ ξ.map v := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i = j <;> by_cases u : k = l <;> simp [tensorConnection, one_apply, h, u]

end

/-! ## Horizontal maps -/

-- Adapted from IsHorizontalOnDisks.commutes; here the domain
-- of plots uses a single choice of number field embedding.
theorem Map.horizontal_fits (f : X.Map Y) (h : X.Fits ω) (k : Y.Fits ν) :
    rightMulDifferentials ν f.dR + f.dR.map (D ℚ H.A) = leftMulDifferentials f.dR ω := by
  ext i j
  apply sub_eq_zero.mp
  apply Plot.detect
  intro g
  rw [_root_.map_sub, sub_eq_zero]
  refine congrArg (fun Z : Matrix m n ℂ => Z i j)
    (show (_ + f.dR.map (D ℚ H.A)).map g.hit = (leftMulDifferentials f.dR ω).map g.hit from ?_)
  rw [map_add_forms, map_lmul, map_rmul]
  have d : HasMatrixDerivAtZero (fun z => f.dR.map (H.eval (g.pt z)))
      ((f.dR.map (D ℚ H.A)).map g.hit) := fun _ _ => g.der _
  have eq := ((k.jet g).mul d).unique
    ((HasMatrixDerivAtZero.const (f.β.map (algebraMap ℚ ℂ))).mul (h.jet g))
    (Eventually.of_forall fun _ => f.comm _)
  rw [Matrix.zero_mul, zero_add] at eq
  apply mat_cancel_left (minj_gl (Y.P (g.pt 0)))
  rw [Matrix.mul_add, ← Matrix.mul_assoc, eq, ← Matrix.mul_assoc, ← f.comm, Matrix.mul_assoc]

theorem Map.horizontal (f : X.Map Y) (h : X.Sound) (k : Y.Sound) :
    rightMulDifferentials Y.conn f.dR + f.dR.map (D ℚ H.A) = leftMulDifferentials f.dR X.conn :=
  f.horizontal_fits h.conn k.conn

/-! ## Connection calculation API -/

lemma sum_conn (h : X.Sound) (k : Y.Sound) :
    (X.sum Y).conn = fromBlocks X.conn 0 0 Y.conn :=
  (h.conn.sum k.conn).conn

lemma tensor_conn (h : X.Sound) (k : Y.Sound) :
    (X.tensor Y).conn = tensorConnection X.conn Y.conn :=
  (h.conn.tensor k.conn).conn

lemma dual_conn (h : X.Sound) : X.dual.conn = -X.connᵀ :=
  h.conn.dual.conn

lemma powers_conn (i) : (Panel.powers p H n i).conn = 0 :=
  (Fits.powers i).conn

lemma pull_conn (h : X.Sound) (f : Pass J H) :
    (X.pull f).conn = X.conn.map (forms f.ψ) :=
  (h.conn.pull f).conn

variable {B : Type} [CommRing B] [Algebra ℚ B]

lemma Map.commutes (f : X.Map Y) (h : X.Sound) (k : Y.Sound)
    (x : H.A →+* B) (d : Derivation ℚ B B) :
    Y.matrix x d * f.dR.map x + (f.dR.map x).map d = f.dR.map x * X.matrix x d := by
  have e := congrArg (·.map (impulse x d)) (f.horizontal h k)
  rw [map_add_forms, map_lmul, map_rmul] at e
  rw [show (f.dR.map x).map d = (f.dR.map (D ℚ H.A)).map (impulse x d) from
    Matrix.ext fun _ _ => (impulse_D ..).symm]
  exact e

section

lemma sum_matrix (h : X.Sound) (k : Y.Sound) (x : H.A →+* B) (d : Derivation ℚ B B) :
    (X.sum Y).matrix x d = fromBlocks (X.matrix x d) 0 0 (Y.matrix x d) := by
  simp [matrix, sum_conn h k, fromBlocks_map]

lemma tensor_matrix (h : X.Sound) (k : Y.Sound) (x : H.A →+* B) (d : Derivation ℚ B B) :
    (X.tensor Y).matrix x d = X.matrix x d ⊗ₖ 1 + 1 ⊗ₖ Y.matrix x d := by
  simp only [matrix, tensor_conn h k, map_tensorForm]

lemma dual_matrix (h : X.Sound) (x : H.A →+* B) (d : Derivation ℚ B B) :
    X.dual.matrix x d = -(X.matrix x d)ᵀ := by
  rw [matrix, dual_conn h]
  ext; exact _root_.map_neg (impulse x d) _

lemma powers_matrix (i) (x : H.A →+* B) (d : Derivation ℚ B B) :
    (Panel.powers p H n i).matrix x d = 0 := by simp [matrix, powers_conn]

lemma impulse_comp {A C : Type} [CommRing A] [Algebra ℚ A] [CommRing C] [Algebra ℚ C]
    (x : A →+* B) (f : C →+* A) (d : Derivation ℚ B B) (u) :
    impulse x d (forms f u) = impulse (x.comp f) d u := by
  let : RingHomCompTriple f x (x.comp f) := ⟨rfl⟩
  exact DFunLike.congr_fun (show (impulse x d).comp (forms f) = impulse (x.comp f) d from
    LinearMap.ext_on_range (span_range_derivation ℚ C) (fun c => by
      rw [LinearMap.comp_apply, forms_D, impulse_D, impulse_D]; rfl)) u

lemma pull_matrix (h : X.Sound) (f : Pass J H) (x : J.A →+* B) (d : Derivation ℚ B B) :
    (X.pull f).matrix x d = X.matrix (x.comp f.ψ) d := by
  rw [matrix, pull_conn h]
  exact Matrix.ext fun _ _ => impulse_comp ..

end
end
end Panel

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
