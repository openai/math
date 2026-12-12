module

public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinCalculus

/-!
# Maps between comparisons

In a marked space over an affine base, suppose we have a map
of comparisons `C' b = F C` (constant Betti matrix b,
algebraic de Rham matrix F).

* If our comparisons are horizontal for algebraic connections,
  and there are enough disks (e.g. marked space is a covering
  of smooth base), then F intertwines those connections.
* In the split mono (or epi) case we can produce a horizontal
  connection form for C from one for C' (resp. C' from C),
  *even on small marked spaces*.

The horizontal equations are tested on analytic disks.
-/

noncomputable section

open Matrix Filter Topology KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open FieldDifferentials

variable {l m n : Type*}

section HasMatrixDerivAtZero
variable {f : ℂ → Matrix l m ℂ} {f' : Matrix l m ℂ}
  {g : ℂ → Matrix m n ℂ} {g' : Matrix m n ℂ}

@[expose] public def HasMatrixDerivAtZero (f : ℂ → Matrix l m ℂ) (f' : Matrix l m ℂ) : Prop :=
  ∀ i j, HasDerivAt (fun z => f z i j) (f' i j) 0

public lemma HasMatrixDerivAtZero.mul [Fintype m] (hf : HasMatrixDerivAtZero f f') (hg : HasMatrixDerivAtZero g g') :
    HasMatrixDerivAtZero (fun z => f z * g z) (f' * g 0 + f 0 * g') := by
  intro i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)

public lemma HasMatrixDerivAtZero.const (x : Matrix l m ℂ) : HasMatrixDerivAtZero (fun _ => x) 0 :=
  fun _ _ => hasDerivAt_const ..

public lemma HasMatrixDerivAtZero.mul_const [Fintype m] (hf : HasMatrixDerivAtZero f f') (x : Matrix m n ℂ) :
    HasMatrixDerivAtZero (fun z => f z * x) (f' * x) := by
  simpa using hf.mul (HasMatrixDerivAtZero.const x)

public lemma HasMatrixDerivAtZero.congr {h h'} (hf : HasMatrixDerivAtZero f f') (eq : h =ᶠ[𝓝 0] f) (der : f' = h') :
    HasMatrixDerivAtZero h h' := by
  subst h'
  exact fun i j => (hf i j).congr_of_eventuallyEq <|
    eq.mono fun _ hz => congrArg (fun u : Matrix l m ℂ => u i j) hz

public lemma HasMatrixDerivAtZero.unique {h h'} (hf : HasMatrixDerivAtZero f f') (hh : HasMatrixDerivAtZero h h')
    (eq : f =ᶠ[𝓝 0] h) : f' = h' :=
  Matrix.ext fun i j => (hf i j).unique (hh.congr eq rfl i j)

end HasMatrixDerivAtZero

variable {K A : Type*} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]

private lemma AnalyticDisk.map_contractDifferential_mul (γ : AnalyticDisk K A) [Fintype m]
    (x : Matrix l m A) (y : Matrix m n Ω[A⁄K]) :
    (leftMulDifferentials x y).map γ.contractDifferential = x.map (γ.point 0) * y.map γ.contractDifferential := by
  ext i j
  simp only [leftMulDifferentials, map_apply, of_apply, map_sum, LinearMap.map_smulₛₗ, mul_apply]
  rfl

private lemma AnalyticDisk.map_contractDifferential_rightMul (γ : AnalyticDisk K A) [Fintype m]
    (x : Matrix l m Ω[A⁄K]) (y : Matrix m n A) :
    (rightMulDifferentials x y).map γ.contractDifferential = x.map γ.contractDifferential * y.map (γ.point 0) := by
  ext i j
  simp only [rightMulDifferentials, map_apply, of_apply, map_sum, LinearMap.map_smulₛₗ, mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma map_contractDifferential_sub (γ : AnalyticDisk K A) (x y : Matrix n m Ω[A⁄K]) :
    (x-y).map γ.contractDifferential = x.map γ.contractDifferential - y.map γ.contractDifferential := by
  ext i j
  exact _root_.map_sub γ.contractDifferential (x i j) (y i j)

private lemma AnalyticDisk.hasMatrixDerivAtZero (γ : AnalyticDisk K A) (x : Matrix n m A) :
    HasMatrixDerivAtZero (fun z => x.map (γ.point z)) ((x.map (D K A)).map γ.contractDifferential) :=
  fun _ _ => γ.hasDerivAt_contractDifferential _

variable [Fintype n] [Fintype m]
  {T : Type*} [TopologicalSpace T] {x : T → AffineComplexPoint K A}
  {C : T → Matrix n n ℂ} {C' : T → Matrix m m ℂ}
  {ω : Matrix n n Ω[A⁄K]} {ω' : Matrix m m Ω[A⁄K]}

public lemma IsHorizontalOnDisks.hasMatrixDerivAtZero (h : IsHorizontalOnDisks x C ω) (γ : AnalyticDisk K A) (t : ℂ → T)
    (ht : ContinuousAt t 0) (he : ∀ᶠ z in 𝓝 0, x (t z) = γ.point z) :
    HasMatrixDerivAtZero (fun z => C (t z)) (-(ω.map γ.contractDifferential * C (t 0))) :=
  h γ t ht he

public theorem IsHorizontalOnDisks.commutes [DecidableEq n] [Algebra.Smooth K A]
    (h : IsHorizontalOnDisks x C ω) (h' : IsHorizontalOnDisks x C' ω')
    (lift : ∀ γ : AnalyticDisk K A, ∃ t : ℂ → T,
      ContinuousAt t 0 ∧ ∀ᶠ z in 𝓝 0, x (t z) = γ.point z)
    (inv : ∀ t, IsUnit (C t))
    (b : Matrix m n ℂ) (F : Matrix m n A)
    (comm : ∀ t, C' t * b = F.map (x t) * C t)
    (i j) :
    D K A (F i j) + ∑ k, F k j • ω' i k = ∑ k, F i k • ω k j := by
  rw [← eq_sub_iff_add_eq]
  change (F.map (D K A)) i j = (leftMulDifferentials F ω - rightMulDifferentials ω' F) i j
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_contractDifferential_eq_zero
  intro γ
  obtain ⟨t,ht,he⟩ := lift γ
  have d := ((h'.hasMatrixDerivAtZero γ t ht he).mul_const b).unique ((γ.hasMatrixDerivAtZero F).mul (h.hasMatrixDerivAtZero γ t ht he)) (by
    filter_upwards [he] with z hz; rw [comm, hz])
  rw [Matrix.neg_mul, Matrix.mul_assoc, comm, he.self_of_nhds, ← Matrix.mul_assoc,
    Matrix.mul_neg, ← Matrix.mul_assoc] at d
  have dm : (F.map (D K A)).map γ.contractDifferential * C (t 0) =
      (leftMulDifferentials F ω - rightMulDifferentials ω' F).map γ.contractDifferential * C (t 0) := by
    rw [map_contractDifferential_sub, AnalyticDisk.map_contractDifferential_mul, AnalyticDisk.map_contractDifferential_rightMul, Matrix.sub_mul]
    rw [sub_eq_add_neg, d, add_comm _ (-_), ← add_assoc, add_neg_cancel, zero_add]
  replace dm := congrArg (· * ((inv (t 0)).unit⁻¹).val) dm
  simp only [Matrix.mul_assoc, IsUnit.mul_val_inv, Matrix.mul_one] at dm
  exact (_root_.map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg (fun z => z i j) dm))

private theorem IsHorizontalOnDisks.of_factored_comparison
    (h : IsHorizontalOnDisks x C' ω') (F : Matrix m n A) (G : Matrix n m A)
    (hb : ∀ t, ∃ b : Matrix m n ℂ,
      C' t * b = F.map (x t) * C t ∧
      ∀ u, C u = G.map (x u) * C' u * b) :
    IsHorizontalOnDisks x C (rightMulDifferentials (leftMulDifferentials G ω' - G.map (D K A)) F) := by
  intro γ t ht he
  obtain ⟨b,comm,eq⟩ := hb (t 0)
  apply (((γ.hasMatrixDerivAtZero G).mul (h.hasMatrixDerivAtZero γ t ht he)).mul_const b).congr
    (h' := -((rightMulDifferentials (leftMulDifferentials G ω' - G.map (D K A)) F).map γ.contractDifferential * C (t 0)))
  · filter_upwards [he] with z hz
    rw [← hz, ← eq]
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg, ← Matrix.sub_mul,
      Matrix.mul_assoc, comm, he.self_of_nhds, AnalyticDisk.map_contractDifferential_rightMul, map_contractDifferential_sub,
      AnalyticDisk.map_contractDifferential_mul, Matrix.mul_assoc, ← Matrix.neg_mul, neg_sub]

public theorem IsHorizontalOnDisks.mono [DecidableEq n]
    (h : IsHorizontalOnDisks x C' ω') (b : Matrix m n ℂ) (F : Matrix m n A)
    (G : Matrix n m A) (split : G * F = 1)
    (comm : ∀ t, C' t * b = F.map (x t) * C t) :
    IsHorizontalOnDisks x C (rightMulDifferentials (leftMulDifferentials G ω' - G.map (D K A)) F) := by
  refine h.of_factored_comparison _ _ fun t => ⟨b, comm t, fun u => ?_⟩
  rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ← Matrix.map_mul,
    split, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), Matrix.one_mul]

public theorem IsHorizontalOnDisks.epi [DecidableEq n] [DecidableEq m]
    (h : IsHorizontalOnDisks x C ω)
    (inv : ∀ t, IsUnit (C t)) (inv' : ∀ t, IsUnit (C' t))
    (b : Matrix m n ℂ) (F : Matrix m n A) (G : Matrix n m A)
    (split : F * G = 1)
    (comm : ∀ t, C' t * b = F.map (x t) * C t) :
    IsHorizontalOnDisks x C' (rightMulDifferentials (leftMulDifferentials F ω - F.map (D K A)) G) := by
  refine h.of_factored_comparison _ _ fun t => ?_
  -- Split b using the given splitting on the de Rham side at t.
  let i := ((inv t).unit⁻¹).val * (G.map (x t) * C' t)
  have e : C t * i = G.map (x t) * C' t := by
    unfold i
    rw [← Matrix.mul_assoc, IsUnit.mul_val_inv, Matrix.one_mul]
  refine ⟨i,e, fun u => ?_⟩
  have ei : b * i = 1 := by
    apply (inv' t).mul_right_inj.mp
    rw [← Matrix.mul_assoc, comm, Matrix.mul_assoc, e, ← Matrix.mul_assoc,
      ← Matrix.map_mul, split, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
      Matrix.one_mul, Matrix.mul_one]
  rw [← comm, Matrix.mul_assoc, ei, Matrix.mul_one]

public theorem IsHorizontalOnDisks.unique [Algebra.Smooth K A] [DecidableEq n]
    {ν : Matrix n n Ω[A⁄K]} (h : IsHorizontalOnDisks x C ω) (h' : IsHorizontalOnDisks x C ν)
    (lift : ∀ γ : AnalyticDisk K A, ∃ t : ℂ → T,
      ContinuousAt t 0 ∧ ∀ᶠ z in 𝓝 0, x (t z) = γ.point z)
    (inv : ∀ t, IsUnit (C t)) :
    ω = ν := by
  ext i j
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_contractDifferential_eq_zero
  intro γ
  obtain ⟨t,ht,he⟩ := lift γ
  have d := (h.hasMatrixDerivAtZero γ t ht he).unique (h'.hasMatrixDerivAtZero γ t ht he) (.refl _ _)
  have e := (inv _).mul_left_inj.mp (neg_inj.mp d)
  rw [_root_.map_sub, sub_eq_zero]
  exact congrArg (fun z => z i j) e

/-- Typical source of enough disk lifts: a marked space surjectively
and locally homeomorphically over the point space. -/
public lemma AnalyticDisk.exists_lift {ι : Type*} (a : ι → A) {s : Set (ι → ℂ)}
    (inj : Function.Injective (fun y : AffineComplexPoint K A => y ∘ a))
    (mem : ∀ y : AffineComplexPoint K A, y ∘ a ∈ s)
    (p : T → s) (eq : ∀ t, x t ∘ a = (p t : ι → ℂ))
    (surj : Function.Surjective p) (loc : IsLocalHomeomorph p)
    (γ : AnalyticDisk K A) :
    ∃ t : ℂ → T, ContinuousAt t 0 ∧ ∀ᶠ z in 𝓝 0, x (t z) = γ.point z := by
  let f (z) : s := ⟨_,mem (γ.point z)⟩
  have cf : ContinuousAt f 0 := (continuousAt_pi.mpr
    (fun i => (γ.analytic (a i)).continuousAt)).codRestrict (fun z => mem (γ.point z))
  obtain ⟨t,ht⟩ := surj (f 0)
  obtain ⟨e,he,rfl⟩ := loc t
  have hf : f 0 ∈ e.target := ht ▸ e.map_source he
  refine ⟨e.symm ∘ f, (e.symm.continuousAt hf).comp cf, ?_⟩
  filter_upwards [cf.eventually (e.open_target.mem_nhds hf)] with z hz
  exact inj <| (eq _).trans (congrArg Subtype.val (e.right_inv hz))

end OAI.NumberTheory.Transcendence.IteratedPeriods
