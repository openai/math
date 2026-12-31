module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Tangential
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal
public import OAI.NumberTheory.Langlands.Euler.Core
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Langlands.Euler.Chain
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Width lift and leading-coefficient test

The widths `costume` represent the letters of the normal polynomial,
i.e. c₁ of (larger lattice)/(smaller lattice) at each step. The normal
polynomial in those directions extracts the leading self trace from the
mass function encoded by a tangential stencil.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MvPolynomial


open scoped Pointwise in
private lemma agree {ι : Type*} {n : ℕ} {p : MvPolynomial ι ℚ}
    (hp : p.IsHomogeneous n) (f g : MvPolynomial ι ℚ →ₗ[ℚ] ℂ)
    (h : ∀ ls : List ι, ls.length = n → f (ls.map X).prod = g (ls.map X).prod) :
    f p = g p := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hp
  have aux (d : ℕ) (x : MvPolynomial ι ℚ) (hx : x ∈ Set.range X ^ d) :
      ∃ ls : List ι, ls.length = d ∧ x = (ls.map X).prod := by
    induction d generalizing x with
    | zero =>
      rw [pow_zero] at hx
      exact ⟨[],rfl,hx⟩
    | succ d ih =>
      rw [pow_succ'] at hx
      obtain ⟨-,⟨j,rfl⟩,y,hy,rfl⟩ := hx
      obtain ⟨ls,len,rfl⟩ := ih y hy
      exact ⟨j::ls, by simp [len], rfl⟩
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ls,len,rfl⟩ := aux n x hx
    exact h ls len
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,hx]

section

variable {σ : Type*} [Finite σ]

private abbrev cx (x : σ → ℝ) : σ → ℂ := fun i => x i


private lemma arrow (p : MvPolynomial σ ℂ) (x y : σ → ℝ) :
    HasDerivAt (fun t : ℝ => eval (cx (x+t • y)) p)
      (eval (cx x) (Euler.diff (Euler.dir (cx y)) p)) 0 := by
  have h := ((Euler.line (cx x) (cx y) p).hasDerivAt _).comp_ofReal (z:=0)
  rw [Euler.derivative_line,Euler.eval_line,Complex.ofReal_zero,zero_smul,add_zero] at h
  convert h using 1
  funext t
  rw [Euler.eval_line]
  congr 2
  ext i
  simp [cx]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (F : StencilForm n V)
  (a : ℂ) (z : V) (L : (σ → ℝ) →ₗ[ℝ] V)

/-- Invariant while consuming width derivatives. -/
private def Agrees (i : ℕ) (ls : List V) (p : MvPolynomial σ ℂ) :=
  ∀ x, eval (cx x) p =
    a * Complex.ofReal (F.table (List.replicate i (z + L x) ++ ls) / i.factorial)

private lemma agrees_arrow {i ls p}
    (h : Agrees F a z L (i+1) ls p) (y : σ → ℝ) :
    Agrees F a z L i (L y :: ls) (Euler.diff (Euler.dir (cx y)) p) := by
  intro x
  refine (arrow p x y).unique ?_
  have e (t : ℝ) : z + L (x + t • y) = z + L x + t • L y := by
    rw [map_add,map_smul,add_assoc]
  unfold Agrees at h
  simp_rw [h,e]
  simpa only [zero_smul,add_zero] using
    ((F.hasDerivAt_divided i ls (z+L x) (L y) 0).ofReal_comp.const_mul a)


private lemma agrees_product {ι : Type*} (v : ι → σ → ℝ)
    (p : MvPolynomial σ ℂ) (h : ∀ x, eval (cx x) p = a * F.vol (z+L x))
    (ks : List ι) (i : ℕ) (hi : i + ks.length = n) :
    Agrees F a z L i (ks.map (L ∘ v))
      (Euler.diff (ks.map (fun j => Euler.dir (cx (v j)))).prod p) := by
  induction ks generalizing i with
  | nil =>
    simp at hi; subst i; simpa [Agrees,StencilForm.vol] using h
  | cons j ks ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,Euler.diff_mul]
    apply agrees_arrow _ _ _ _ (ih _ ?_)
    simp only [List.length_cons] at hi
    omega

end

namespace Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)

open Classical in
/-- Width-price direction for the step Chern class. -/
def costume (i : Fin c.profile.word.length) (j : S.Panel) : ℝ :=
  if j = ⟨c.i,.inl i⟩ then (c.profile.word.get i).charge else 0

end Wall.Shape.Center

namespace Regalia

variable {ι : Type} {n : ℕ}
variable (p₀ : Regalia ι) (m : ℕ) (F : StencilForm n ((ι → ℝ) × ℝ))

/-- The stencil is tangential and evaluation of its leading form
on the constant term of the normal polynomial gives `r`. -/
def Warp (r : ℝ) : Prop :=
  n = 2*m ∧ p₀.Homog m ∧ F.Tips m ∧
  ∃ g : MvPolynomial ι ℚ →ₗ[ℚ] ℝ,
    (∀ ls : List _, ls.length = m → g (ls.map X).prod = F.lead m (ls.map kronecker)) ∧
    g (p₀.normal X 0) = r


variable {p₀ m F}
variable [Finite ι] {r : ℝ}

lemma Warp.trace (hw : p₀.Warp m F r)
    {σ : Type*} [Finite σ] (v : ι → σ → ℝ)
    (L : (σ → ℝ) →ₗ[ℝ] ι → ℝ) (t : ι → ℝ)
    (hv : ∀ i, L (v i) = kronecker i)
    (p : MvPolynomial σ ℂ) (a : ℂ) (y : ℝ)
    (h : ∀ x : σ → ℝ, eval (fun i => (x i : ℂ)) p = a * F.R (t+L x) y) :
    Euler.diff (p₀.normal (fun i => Euler.dir (fun j => (v i j : ℂ))) 0) p =
      C (a * (y^m / m.factorial) * r) := by
  let := Fintype.ofFinite ι
  obtain ⟨hn,hp,ht,g,hg,rfl⟩ := hw
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  rintro w hw
  choose x hx using fun i => hw i (Set.mem_univ i)
  have ew : w = cx x := funext fun i => (hx i).symm
  subst w
  rw [eval_C]
  let D := fun i => Euler.dir (cx (v i))
  let A := aeval (R:=ℚ) D
  have ea : p₀.normal D 0 = A (p₀.normal X 0) := by
    simpa [Function.comp_def,A] using (p₀.map_normal X A.toRingHom 0).symm
  rw [show (fun i => Euler.dir (fun j => (v i j : ℂ))) = D from rfl, ea]

  let f : MvPolynomial ι ℚ →ₗ[ℚ] ℂ :=
    (((aeval (cx x)).toLinearMap.comp
      (LinearMap.flip Euler.diff.toLinearMap p)).restrictScalars ℚ).comp A.toLinearMap
  let b := a * ((y:ℂ)^m / m.factorial)
  let G := b • ((Complex.ofRealCLM.restrictScalars ℚ).toLinearMap.comp g)
  refine agree (hp.homogeneous_normal X (isHomogeneous_X _) _ (isHomogeneous_zero ..)) f G ?_
  intro ls hl
  have e : A (ls.map X).prod = (ls.map D).prod := by
    simp [map_list_prod, List.map_map, Function.comp_def,A]
  let L' := L.prod (0 : (σ → ℝ) →ₗ[ℝ] ℝ)
  have join x : (t,y) + L' x = (t+L x,y) := Prod.ext rfl (add_zero y)
  have hv' : ls.map (L' ∘ v) = (ls.map kronecker).map (fun x => (x,0)) := by
    simp [L',List.map_map, Function.comp_def,hv]
  change eval (cx x) (Euler.diff (A _) p) = b * Complex.ofReal (g _)
  rw [e,hg ls hl, agrees_product F a (t,y) L' v p (fun x => by rw [join]; exact h x)
    ls m (by rw [hn,two_mul,hl]) x, join,hv',F.perm List.perm_append_comm,
    F.table_tangential _ _ ht (by simpa using hl)]
  unfold b; push_cast; ring

end Regalia
end OAI.NumberTheory.Langlands.LatticeModifications
