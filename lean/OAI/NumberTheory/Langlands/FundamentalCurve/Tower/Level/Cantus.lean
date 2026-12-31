module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tempo
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.ED.LocalAPI

/-!
# Playing the horizontal part
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Topology

public lemma omega_harmonic (L : T.Level) (x y : L.harmonic) :
    B.heightScalar.omega x.val y.val = L.harmonic.quat.omega x y := by
  rw [Scalar.omega_apply]
  have e : B.heightScalar.skew.J x.val = (L.harmonic.quat.J x).val :=
    L.fits_harmonic x
  rw [e]; rfl

variable {ι : Type} [Fintype ι]

omit [Division] [HaveHeightSpectrum] in
public lemma keyRows {E : Type} [AddCommGroup E] [Module ℂ E] (u : ι → E) :
    ∃ (x : ι → ι → GaussRat) (w : (ι → ℂ) →ₗ[ℂ] E), ∀ i, w (nc (x i)) = u i := by
  classical
  let b := Pi.basisFun ℂ ι
  refine ⟨fun i => Pi.single i 1, b.constr ℂ u, fun i => ?_⟩
  have e : nc (Pi.single i 1) = b i := by
    ext j
    simp [nc,b,Pi.single_apply,apply_ite]
  rw [e, Module.Basis.constr_basis]

omit [Division] [HaveHeightSpectrum] in
private lemma tl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : E →L[ℂ] E →L[ℂ] ℂ) {x y : ℕ → E} {X Y} (h : Tendsto x atTop (𝓝 X))
    (k : Tendsto y atTop (𝓝 Y)) : Tendsto (fun n => b (x n) (y n)) atTop (𝓝 (b X Y)) :=
  (b.continuous₂.tendsto _).comp (h.prodMk_nhds k)

omit [HaveHeightSpectrum] in
private lemma skew_limit {R : Arith} [R.Compatible] [SkewAPI] {s : Scalar R} (hs : s.Valid)
    {A : ℕ → Diagram ι R.B} (h : ∀ n, s.Horizontal (A n)) {u : (ι → ℂ) →ₗ[ℂ] s.H}
    (g : ∀ x, Tendsto (fun n => gram (A n) x x) atTop (𝓝 ⟪u x,u x⟫_ℂ))
    (v : ∀ x, Tendsto (fun n => s.vec (A n) x) atTop (𝓝 (u x))) (x y) :
    Tendsto (fun n => s.homega (A n) x y) atTop (𝓝 (s.omega (u x) (u y))) := by
  have d (z) := ((Complex.continuous_re.tendsto _).comp (g z)).sub ((v z).norm.pow 2)
  have e := ((d x).mul (d y)).sqrt
  rw [show (⟪u x,u x⟫_ℂ).re = ‖u x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u x),
    sub_self,zero_mul,Real.sqrt_zero] at e
  have t : Tendsto (fun n => s.omega (s.vec (A n) x) (s.vec (A n) y)) atTop
      (𝓝 (s.omega (u x) (u y))) :=
    tl s.omega (v x) (v y)
  refine t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) e)
  rw [dist_comm,dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (SkewAPI.error hs (h n) x y)

variable [SkewAPI] [(lie q).Outlook]

public lemma hasCantus (c : B.R.Compatible) (f : FixedClaims l (T.motion q) B.heightScalar)
    (v : ι → (lie q).harmonic) :
    ∃ (y : ι → ι → GaussRat), ∃ G V, Cantus v y G V := by
  obtain ⟨y,u,e⟩ := keyRows v
  let a := (lie q).height.subtype.comp u
  obtain ⟨G,h⟩ := f.approximates false 0 a fun x => f.height.symm ▸ (u x).property
  let N n := (lie q).realDiagram (G n)
  have H (n) : (lie q).hScalar.Horizontal (G n) := h.horizontal n
  have M (n x) : B.heightScalar.vec (N n) x ∈ (lie q).height := by
    change _ ∈ (T.motion q).height _ true
    rw [← f.height]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ι,_,G n,x,H n,rfl⟩)
  have D (x z) : Tendsto (fun n => gram (N n) x z) atTop (𝓝 ⟪u z,u x⟫_ℂ) :=
    (h.gram x z).congr (fun n => (Outlook.gram_realize (H n) x z).symm)
  refine ⟨y,G,fun n i => ⟨_,M n (nc (y i))⟩,H,fun n => h.rank n 0,fun n i => rfl,?_,?_,?_⟩
  · intro i
    rw [← e i]
    exact tendsto_subtype_rng.mpr (h.vec _)
  · intro i j
    rw [← e,← e]
    exact D _ _
  · intro i j
    rw [← e,← e,← omega_harmonic]
    exact skew_limit (Outlook.ambient_valid (L := lie q))
      (fun n => Outlook.realize (H n)) (u := a) (fun x => D x x) h.vec _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
