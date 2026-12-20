module
public import OAI.NumberTheory.ShaAV.Line.Clearing
public import OAI.NumberTheory.ShaAV.Line.Family
public import OAI.NumberTheory.ShaAV.Line.Saturation
public import OAI.NumberTheory.ShaAV.Line.KernelTest

/-!
# Rigidity of sections by point tests

Consider a line `L` on `X × Y`. Suppose sections on `X` of one fiber line `L_b` are
detected by their values on `a ⊆ X`. Then fiber sections at nearby fibers are detected
by the same points, and vary regularly as soon as their values at these points do.
In particular the locus of `y` such that `L_y` has a nonzero section is closed
(use `a = ∅`).

We first prove the result under a generation hypothesis: for some line `M` with
finite section dimension on `X`, we have enough sections of `M / L` regularly near
the given fiber. This hypothesis is discharged by taking `M` a high twist.
-/

public section

open Filter Module

namespace SAV.PV.Line

open KernelTest

variable {X Y : PV} {ι : Type}

/-- The kernel formulation of detection on a fiber. -/
private lemma detects_iff {L M : X.Line} (a : Set X) (t : ι → X → ℂ)
    (ht : ∀ i, t i ∈ (M / L).Γ) (hb : ∀ x, ∃ i, t i x ≠ 0) :
    Detects a L.Γ ↔ ∀ v : ι → M.Γ, Homogeneous a t v → v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨f, hf⟩ := hv.1.exists_mul hb
    have hreg : f ∈ L.Γ := by
      intro x
      obtain ⟨i, hi⟩ := hb x
      rw [← (ht i x).mul_iff hi, mul_comm f, hf, mul_div_cancel]
      exact (v i).prop x
    have hz : f = 0 := by
      refine h f hreg ?_
      intro x hx
      obtain ⟨i, hi⟩ := hb x
      have := hv.2 i x hx
      rw [← hf, Pi.mul_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hi
    funext i
    exact Subtype.ext ((hf i).symm.trans (by rw [hz, mul_zero]; rfl))
  · intro h f hf he
    let v (i) : M.Γ := ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht i) hf⟩
    have hz : v = 0 := h v ⟨propTo_of_mul f (fun _ => rfl), fun i x hx =>
      show t i x * f x = 0 by rw [he x hx, mul_zero]⟩
    funext x
    obtain ⟨i, hi⟩ := hb x
    have hix : (v i : X → ℂ) x = 0 := by rw [hz]; rfl
    exact (mul_eq_zero.mp hix).resolve_left hi

/-- Joint regularity from regularity in coordinates. -/
private lemma coord_regular [Finite ι] {M : X.Line} [FiniteDimensional ℂ M.Γ]
    {κ : Type} (B : Basis κ ℂ (ι → M.Γ)) (u : Y → ι → M.Γ) {b : Y}
    (hu : ∀ j, Y.RegAt b (fun y => B.repr (u y) j)) (i : ι) (x : X) :
    (constFam X Y M).RegAt (x, b) (fun p => (u p.2 i : X → ℂ) p.1) := by
  letI := FiniteDimensional.fintypeBasisIndex B
  let f (j) (p : X.prod Y) := B.repr (u p.2) j * (B j i : X → ℂ) p.1
  have he : ∑ j, f j = (fun p => (u p.2 i : X → ℂ) p.1) := by
    funext p
    let r : Dual ℂ (ι → M.Γ) := LinearMap.proj p.1 ∘ₗ M.Γ.subtype ∘ₗ LinearMap.proj i
    have hr := congrArg r (B.sum_repr (u p.2))
    simp only [map_sum, map_smul] at hr
    rw [Finset.sum_apply]
    exact hr
  rw [← he]
  refine RegAt.sum fun j _ => ?_
  have hs := (hu j).comp (x := (x, b)) (X.reg_snd Y)
  exact RegAt.scalar_mul hs (constFam_mem (B j i).prop _)

private theorem rigidity_of_generators [Finite ι]
    {L : (X.prod Y).Line} {b : Y} (M : X.Line) [FiniteDimensional ℂ M.Γ]
    (t : ι → X.prod Y → ℂ)
    (ht : ∀ y i, (fun x => t i (x, y)) ∈ (M / row X Y y L).Γ)
    (hb : ∀ y x, ∃ i, t i (x, y) ≠ 0)
    (hr : ∀ i x, (constFam X Y M / L).RegAt (x, b) (t i))
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  let u (y) (i) : M.Γ :=
    ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht y i) (hs y)⟩
  have hratio (i k : ι) (x : X) (hx : t k (x, b) ≠ 0) :
      Y.RegAt b (fun y => t i (x, y) / t k (x, y)) :=
    ((hr k x).col.test hx).mp (hr i x).col
  have hur (i : ι) (x : X) (hx : x ∈ a) :
      Y.RegAt b (fun y => (u y i : X → ℂ) x) := by
    have hr' := (hr i x).col.mul (ha x hx)
    rw [map_div, div_mul_cancel, col_constFam, regAt_one] at hr'
    exact hr'
  obtain ⟨hop, κ, B, hB⟩ := detect_proportional (fun y i x => t i (x, y))
      (hb b) hratio a ((detects_iff a _ (ht b) (hb b)).mp h)
      u (fun y => propTo_of_mul (fun x => s (x, y)) (fun _ => rfl)) hur
  constructor
  · exact hop.mono fun y hy => (detects_iff a _ (ht y) (hb y)).mpr hy
  · intro x
    obtain ⟨i, hi⟩ := hb b x
    rw [← (hr i x).mul_iff hi, mul_div_cancel, mul_comm s]
    exact coord_regular B u hB i x


private theorem rigidity {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  obtain ⟨n, hΓ, κ, hκ, t, ht, hgen⟩ :=
    (X.eventually_Γ_eq.and (L⁻¹).eventually_finite_generators).exists
  haveI : FiniteDimensional ℂ (X.hyper ^ n).Γ := by
    rw [hΓ]
    exact inferInstance
  obtain ⟨u, hu, hne⟩ := (Y.hyper ^ n).exists_nz_frame b
  refine rigidity_of_generators (X.hyper ^ n)
    (fun i p => t i p / u p.2) ?_ ?_ ?_ h s hs ha
  · intro y i
    have hty := row_mem (ht i) y
    unfold row at *
    rw [map_mul, map_inv, map_pow, pull_prod_hyper_left, ← div_eq_mul_inv] at hty
    have he : (fun x => t i (x, y) / u y) = (u y)⁻¹ • (fun x => t i (x, y)) :=
      funext fun x => div_eq_inv_mul ..
    rw [he]
    exact Submodule.smul_mem _ _ hty
  · intro y x
    obtain ⟨i, hi⟩ := hgen (x, y)
    exact ⟨i, div_ne_zero hi (hne y)⟩
  · intro i x
    have hux := hu.comp (x := (x, b)) (X.reg_snd Y)
    have hreg := (ht i (x, b)).div hux (hne b)
    rw [prod_hyper, mul_pow, ← map_pow, ← map_pow,
      mul_right_comm _ _ L⁻¹, mul_div_cancel_right, ← div_eq_mul_inv] at hreg
    exact hreg

/-- Evaluation injectivity is open in the family. -/
theorem isOpen_detects (L : (X.prod Y).Line) (a : Set X) :
    Y.IsOpen {y | Detects a (row X Y y L).Γ} := by
  letI := Y.top
  exact isOpen_iff_mem_nhds.mpr fun b h =>
    (rigidity h (fun _ => 0)
      (fun _ => Submodule.zero_mem _) (fun _ _ => RegAt.zero ..)).1

/-- Fiberwise sections vary regularly as soon as their test values do. -/
theorem regular_of_detects {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    ∀ x, L.RegAt (x, b) s :=
  (rigidity h s hs ha).2

end SAV.PV.Line
