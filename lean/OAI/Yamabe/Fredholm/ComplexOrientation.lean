module

public import OAI.Yamabe.Fredholm.ExactOrientation
public import OAI.Yamabe.Fredholm.SubspaceLimits
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Complex orientations of real vector spaces

Paired basis vectors of the form v, Jv determine the same orientation. This orientation is natural
under complex-linear isomorphisms, direct sums and exact sequences.
-/

namespace OAI

public section

namespace Yamabe.Fredholm

open Function Module

namespace LinearOrientation

variable {U V W : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  {I : U →ₗ[ℝ] U} {J : V →ₗ[ℝ] V} {K : W →ₗ[ℝ] W}
  {m n : ℕ}

/-! ## Determinant -/

private theorem module_exists (hJ : ∀ x, J (J x) = -x) :
    ∃ _ : Module ℂ V, IsScalarTower ℝ ℂ V ∧
      ∀ z : ℂ, ∀ x, z • x = z.re • x + z.im • J x := by
  let : SMul ℂ V := ⟨fun z x => z.re • x + z.im • J x⟩
  have h (z : ℂ) (x : V) : z • x = z.re • x + z.im • J x := rfl
  let : Module ℂ V :=
    { one_smul := fun x => by simp [h]
      mul_smul := fun z w x => by
        simp only [h, Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ, smul_neg,
          smul_add, add_smul, sub_smul, mul_smul]
        abel
      smul_add := fun z x y => by rw [h, map_add, smul_add, smul_add, h, h]; abel
      smul_zero := fun z => by simp [h]
      add_smul := fun z w x => by
        rw [h, h, h, Complex.add_re, Complex.add_im, add_smul, add_smul]; abel
      zero_smul := fun x => by simp [h] }
  exact ⟨inferInstance, .of_algebraMap_smul (fun r x => by rw [h]; simp), h⟩

/-- The real determinant of a complex endomorphism is nonnegative. -/
theorem complex_det_nonneg (hJ : ∀ x, J (J x) = -x)
    (f : V →ₗ[ℝ] V) (hf : ∀ x, f (J x) = J (f x)) :
    0 ≤ LinearMap.det f := by
  obtain ⟨_, _, h⟩ := module_exists hJ
  let g : V →ₗ[ℂ] V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun z x => by simp [h, hf] }
  rw [show f = g.restrictScalars ℝ by ext; rfl, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-! ## Paired bases -/

/-- The basis comes in pairs `v, Jv`. -/
@[expose]
def Paired (J : V →ₗ[ℝ] V) (b : Basis (Fin (n * 2)) ℝ V) : Prop :=
  ∀ i : Fin n, J (b (finProdFinEquiv (i, 0))) = b (finProdFinEquiv (i, 1))

theorem exists_paired [FiniteDimensional ℝ V] (hJ : ∀ x, J (J x) = -x) :
    ∃ (n : ℕ) (b : Basis (Fin (n * 2)) ℝ V), Paired J b := by
  obtain ⟨_, _, h⟩ := module_exists hJ
  have := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  refine ⟨finrank ℂ V, (Complex.basisOneI.smulTower (finBasis ℂ V)).reindex
    ((Equiv.prodComm ..).trans finProdFinEquiv), fun i => ?_⟩
  simp [Basis.smulTower_apply, Complex.coe_basisOneI, h]

private theorem basis_unique (hJ : ∀ x, J (J x) = -x)
    {b : Basis (Fin (n * 2)) ℝ V} {c : Basis (Fin (m * 2)) ℝ V}
    (hb : Paired J b) (hc : Paired J c) :
    basis b = basis c := by
  have hn := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hm := (finrank_eq_card_basis c).trans (Fintype.card_fin _)
  obtain rfl : n = m := by omega
  -- The automorphism taking `b` to `c` is complex-linear.
  let e := b.equiv c (.refl _)
  have he (i) : e (b i) = c i := by simp [e]
  have comm : e.toLinearMap.comp J = J.comp e.toLinearMap := by
    apply b.ext
    intro i
    change e (J (b i)) = J (e (b i))
    rw [he]
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases k
    · exact (congrArg e (hb j)).trans ((he _).trans (hc j).symm)
    · change e (J (b (finProdFinEquiv (j, 1)))) = J (c (finProdFinEquiv (j, 1)))
      rw [← hb j, ← hc j, hJ, hJ, map_neg, he]
  -- So its determinant is positive and it preserves orientations.
  have hd := complex_det_nonneg hJ e.toLinearMap (DFunLike.congr_fun comm)
  have hm := (map_eq_iff e (basis b)).mpr
    (hd.lt_of_ne (LinearEquiv.isUnit_det' e).ne_zero.symm)
  rw [← hm, map_basis, show b.map e = c by ext; simp [he]]

/-- A paired basis gives the complex orientation. -/
theorem complex_eq_basis (hJ : ∀ x, J (J x) = -x)
    (b : Basis (Fin (n * 2)) ℝ V) (hb : Paired J b) :
    complex J = basis b := by
  have ex : ∃ o : LinearOrientation V, ∃ (m : ℕ) (c : Basis (Fin (m * 2)) ℝ V), o = basis c ∧ Paired J c :=
    ⟨_, n, b, rfl, hb⟩
  obtain ⟨_, _, he, hc⟩ := Classical.epsilon_spec ex
  rw [complex]
  exact he.trans (basis_unique hJ hc hb)

theorem complex_eq_pos_of_subsingleton [Subsingleton V] (J : V →ₗ[ℝ] V) :
    complex J = pos V :=
  (complex_eq_basis (n := 0) (J := J) (fun _ => Subsingleton.elim ..)
    (Basis.empty V : Basis (Fin 0) ℝ V) (fun i => i.elim0)).trans (basis_fin_zero _)

theorem even_finrank [FiniteDimensional ℝ V] (hJ : ∀ x, J (J x) = -x) :
    Even (finrank ℝ V) := by
  obtain ⟨n, b, _⟩ := exists_paired hJ
  rw [finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨n, Nat.mul_two n⟩

/-! ## Naturality and products -/

/-- Naturality of complex orientations. -/
theorem map_complex [FiniteDimensional ℝ V] (hJ : ∀ x, J (J x) = -x)
    (e : V ≃ₗ[ℝ] W) (he : ∀ x, e (J x) = K (e x)) :
    map e (complex J) = complex K := by
  have hK (x) : K (K x) = -x := by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [← he, ← he, hJ, map_neg]
  obtain ⟨_, b, hb⟩ := exists_paired hJ
  rw [complex_eq_basis hJ b hb, map_basis, complex_eq_basis hK (b.map e)]
  intro i
  rw [Basis.map_apply, Basis.map_apply, ← he, hb i]

theorem map_complex_of_bijective [FiniteDimensional ℝ V] (hJ : ∀ x, J (J x) = -x)
    {f : V →ₗ[ℝ] W} (hf : Bijective f) (comm : ∀ x, f (J x) = K (f x)) :
    fmap f (complex J) = complex K := by
  rw [fmap_of_bijective hf]
  exact map_complex hJ _ comm

theorem prod_sq (hJ : ∀ x, J (J x) = -x) (hK : ∀ x, K (K x) = -x)
    (x : V × W) : J.prodMap K (J.prodMap K x) = -x :=
  Prod.ext (hJ x.1) (hK x.2)

/-- Compatibility with products. -/
theorem prod_complex [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hJ : ∀ x, J (J x) = -x) (hK : ∀ x, K (K x) = -x) :
    prod (complex J) (complex K) = complex (J.prodMap K) := by
  obtain ⟨n, b, hb⟩ := exists_paired hJ
  obtain ⟨m, c, hc⟩ := exists_paired hK
  -- Concatenating paired bases gives another paired basis.
  have h := Nat.add_mul n m 2
  rw [complex_eq_basis hJ b hb, complex_eq_basis hK c hc, prod_basis,
    ← basis_reindex_finCongr (basisProd b c) h.symm]
  symm
  apply complex_eq_basis (prod_sq hJ hK)
  intro i
  rw [Basis.reindex_apply, Basis.reindex_apply, finCongr_symm, finCongr_apply, finCongr_apply]
  cases i using Fin.addCases with
  | left i =>
    have eq (k : Fin 2) : Fin.cast h (finProdFinEquiv (Fin.castAdd m i, k)) =
        Fin.castAdd (m * 2) (finProdFinEquiv (i, k)) := rfl
    rw [eq, eq, basisProd_castAdd, basisProd_castAdd]
    exact Prod.ext (hb i) (map_zero K)
  | right i =>
    have eq (k : Fin 2) : Fin.cast h (finProdFinEquiv (Fin.natAdd n i, k)) =
        Fin.natAdd (n * 2) (finProdFinEquiv (i, k)) := by
      ext
      simp only [Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_natAdd]
      omega
    rw [eq, eq, basisProd_natAdd, basisProd_natAdd]
    exact Prod.ext (map_zero J) (hc i)

/-! ## Short exact sequences -/

/-- Make a map complex-linear by averaging. -/
@[expose] noncomputable def complexPart (J : V →ₗ[ℝ] V) (K : W →ₗ[ℝ] W)
    (f : V →ₗ[ℝ] W) : V →ₗ[ℝ] W :=
  (1 / 2 : ℝ) • (f - K.comp (f.comp J))

theorem complexPart_apply (f : V →ₗ[ℝ] W) (x : V) :
    complexPart J K f x = (1 / 2 : ℝ) • (f x - K (f (J x))) := rfl

theorem complexPart_comm (hJ : ∀ x, J (J x) = -x) (hK : ∀ x, K (K x) = -x)
    (f : V →ₗ[ℝ] W) (x : V) :
    complexPart J K f (J x) = K (complexPart J K f x) := by
  simp [complexPart_apply, hJ, hK, add_comm]

private theorem half_sub (x : V) : (1 / 2 : ℝ) • (x - -x) = x := by
  rw [sub_neg_eq_add, smul_add, ← add_smul, add_halves, one_smul]

variable {i : U →ₗ[ℝ] V} {p : V →ₗ[ℝ] W}

theorem exists_complex_split
    (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p)
    (hI : ∀ x, I (I x) = -x) (hJ : ∀ x, J (J x) = -x) (hK : ∀ x, K (K x) = -x)
    (ci : ∀ x, i (I x) = J (i x)) (cp : ∀ x, p (J x) = K (p x)) :
    ∃ s : (U × W) ≃ₗ[ℝ] V, (∀ x, s (x, 0) = i x) ∧ (∀ x, p (s x) = x.2) ∧
      (∀ x, s (I.prodMap K x) = J (s x)) := by
  obtain ⟨s, hl, hr⟩ := exists_split hi h hp
  -- Average an arbitrary splitting to get a complex-linear one.
  let t := complexPart (I.prodMap K) J s.toLinearMap
  have hl' (x) : t (x, 0) = i x := by
    rw [complexPart_apply]
    simp only [LinearEquiv.coe_coe, LinearMap.prodMap_apply, map_zero, hl, ci, hJ, half_sub]
  have hr' (x) : p (t x) = x.2 := by
    rw [complexPart_apply]
    simp only [LinearEquiv.coe_coe, map_smul, map_sub, cp, hr, LinearMap.prodMap_apply, hK,
      half_sub]
  exact ⟨LinearEquiv.ofBijective t (bijective_of_ses hi h t hl' hr'), hl', hr',
    complexPart_comm (prod_sq hI hK) hJ _⟩

/-- Compatibility with short exact sequences. -/
theorem exactSequence_complex [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p)
    (hI : ∀ x, I (I x) = -x) (hJ : ∀ x, J (J x) = -x) (hK : ∀ x, K (K x) = -x)
    (ci : ∀ x, i (I x) = J (i x)) (cp : ∀ x, p (J x) = K (p x)) :
    exactSequence i p (complex I) (complex K) = complex J := by
  obtain ⟨s, hl, hr, hc⟩ := exists_complex_split hi h hp hI hJ hK ci cp
  rw [seq_eq_map s hl hr, prod_complex hI hK, map_complex (prod_sq hI hK) s hc]

end LinearOrientation

/-! ## Continuity -/

open Filter
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter X}

/-- Complex orientations vary continuously with complex structures. -/
theorem SubspaceLimit.complex {Ks : X → Submodule ℝ E} {K : Submodule ℝ E}
    (c : SubspaceFrame l Ks K)
    {Js : ∀ x, Ks x →ₗ[ℝ] Ks x} {J : K →ₗ[ℝ] K}
    (hs : ∀ᶠ x in l, ∀ v, Js x (Js x v) = -v) (hJ : ∀ v, J (J v) = -v)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => (Js x (vs x) : E)) l (𝓝 (J v : E))) :
    SubspaceLimit l Ks (fun x => LinearOrientation.complex (Js x)) K (LinearOrientation.complex J) := by
  have := c.finite_dimensional
  -- The complex-linear parts of the chart maps also converge to inclusion.
  let f x := LinearOrientation.complexPart J (Js x) (c.map x)
  have hf (v : K) : Tendsto (fun x => (f x v : E)) l (𝓝 (v : E)) := by
    have hv := lim _ _ (c.converges (J v))
    rw [hJ] at hv
    exact (((c.converges v).sub hv).const_smul (1 / 2 : ℝ)).mono_right
      (by rw [show ((-v : K) : E) = - (v : E) from rfl, LinearOrientation.half_sub])
  refine ⟨c, ?_⟩
  -- Thus they give the same orientation transport eventually.
  filter_upwards [hs, c.eventually_fmap hf] with x hsq hx
  rw [← hx.2]
  exact LinearOrientation.map_complex_of_bijective hJ hx.1 (LinearOrientation.complexPart_comm hJ hsq _)

/-- On a fixed space complex orientation is locally constant in the structure. -/
theorem LinearOrientation.eventually_complex [FiniteDimensional ℝ E]
    {Js : X → (E →ₗ[ℝ] E)} {J : E →ₗ[ℝ] E}
    (hs : ∀ᶠ x in l, ∀ v, Js x (Js x v) = -v) (hJ : ∀ v, J (J v) = -v)
    (lim : ∀ v, Tendsto (fun x => Js x v) l (𝓝 (J v))) :
    ∀ᶠ x in l, LinearOrientation.complex (Js x) = LinearOrientation.complex J := by
  let f x := LinearOrientation.complexPart J (Js x) LinearMap.id
  have hf (v) : Tendsto (fun x => f x v) l (𝓝 v) := by
    have hv := lim (J v)
    rw [hJ] at hv
    exact (((tendsto_const_nhds (x := v)).sub hv).const_smul (1 / 2 : ℝ)).mono_right
      (by rw [LinearOrientation.half_sub])
  filter_upwards [hs, LinearOrientation.eventually_fmap_id hf] with x hsq hx
  rw [← LinearOrientation.map_complex_of_bijective hJ hx.1 (LinearOrientation.complexPart_comm hJ hsq _), hx.2, SignEquiv.refl_apply]

end Yamabe.Fredholm

end

end OAI
