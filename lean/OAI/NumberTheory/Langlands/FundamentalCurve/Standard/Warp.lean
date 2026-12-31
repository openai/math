module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Strings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetBundle

/-!
# Harmonic frame changes on tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

/-- Forget invertibility. -/
def dropGL {X : Type} [TopologicalSpace X] (a : C(X, FrameGL ι)) : C(X, Matrix ι ι ℂ) :=
  ⟨_, Units.continuous_val.comp a.continuous⟩

variable {R S T : CommAlgCat.{0} k} {d : Deco R} {e : Deco S} {g : Deco T}
  {f : R ⟶ S} {f' : S ⟶ T}

/-- Matrices on the test. -/
abbrev LeafMat (R : CommAlgCat.{0} k) (ν ι : Type) := C(PrimeSpectrum R, Matrix ν ι ℂ)

def layersOf (a : LeafMat S ν ι) : Matrix ν ι (Complexes S) :=
  Matrix.of fun i j => ⟨fun p => a p i j, a.continuous.matrix_elem _ _⟩

/-- Transition over a ring arrow. -/
def warp (h : d.Hom e f) (a : LeafMat S ν ι) :
    Col ι d.O →ₗ[ℂ] Col ν e.O :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ mv e.act (layersOf a) ∘ₗ
    (WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ cols h.omap

namespace warp
omit [Fintype μ]
omit [DecidableEq ι] [DecidableEq ν] [DecidableEq μ]
omit [Fintype ν] in
theorem apply (h : d.Hom e f) (a : LeafMat S ν ι) (x r) :
    warp h a x r = ∑ c, e.act (layersOf a r c) (h.omap (x c)) := rfl

theorem comp (h : d.Hom e f) (h' : e.Hom g f') {f''} (h'' : d.Hom g f'')
    {a : LeafMat S ν ι} {b : LeafMat T μ ν} {c : LeafMat T μ ι}
    (eq : f ≫ f' = f'') (mat : ∀ p, b p * a (spaceMap f'.op p) = c p) (x) :
    warp h' b (warp h a x) = warp h'' c x := by
  subst f''
  have w : layersOf c = layersOf b * layersOf (a.comp (spaceMap f'.op)) := by
    ext i j p
    simp [Matrix.mul_apply, layersOf, ← mat]
  ext i
  rw [apply h'',w]
  simp_rw [apply, Matrix.mul_apply, map_sum, map_mul,
    LinearMap.sum_apply, Module.End.mul_apply, h.omap_comp h', h'.omap_act]
  rw [Finset.sum_comm]
  rfl

omit [Fintype ν] in
theorem const (h : d.Hom e f) {a : LeafMat S ν ι} {b} (c : ∀ p, a p = b) (x) :
    warp h a x = mix b (cols h.omap x) := by
  have w : layersOf a = b.map (algebraMap ℂ (Complexes S)) := by
    ext i j p
    change a p i j = b i j
    rw [c]
  ext i
  rw [apply,w]
  simp_rw [Matrix.map_apply, AlgHom.commutes]
  rfl
theorem sq {R' : CommAlgCat k} {e' : Deco R'}
    {f₁ : R ⟶ S} {f₂ : S ⟶ T} {f₃ : R ⟶ R'} {f₄ : R' ⟶ T}
    (h : d.Hom e f₁) (h₂ : e.Hom g f₂) (h₃ : d.Hom e' f₃) (h₄ : e'.Hom g f₄)
    {a : LeafMat S ν ι} {b : LeafMat T μ ν}
    {j : Type} [Fintype j] {c : LeafMat R' j ι} {m : LeafMat T μ j}
    (eq : f₁ ≫ f₂ = f₃ ≫ f₄)
    (mat : ∀ p, b p * a (spaceMap f₂.op p) = m p * c (spaceMap f₄.op p)) (x) :
    warp h₂ b (warp h a x) = warp h₄ m (warp h₃ c x) := by
  let k : LeafMat T μ ι := ⟨_, m.continuous.matrix_mul (c.comp (spaceMap f₄.op)).continuous⟩
  rw [comp h h₂ (h₃.comp h₄) (c := k) eq mat]
  exact (comp h₃ h₄ (h₃.comp h₄) rfl (fun _ => rfl) x).symm

theorem id [DecidableEq ι] {f} (h : d.Hom d f) {a : LeafMat R ι ι} (c : ∀ p, a p = 1)
    (eq : f = 𝟙 R) x : warp h a x = x := by
  subst f
  rw [const _ c, mix_one]
  exact PiLp.ext fun _ => d.omap_id _
omit [Fintype ν] in
theorem small [HaveOmega k] (h : d.Hom e f) (a : LeafMat S ν ι) {x : ℕ → Col ι d.O}
    (hx : ∀ i, d.Small (fun n => x n i)) (r) :
    e.Small (fun n => warp h a (x n) r) := by
  classical
  simp only [apply]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using e.small_zero
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (((hx i).map h).act (fun _ => le_rfl)).add ih

end warp
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
