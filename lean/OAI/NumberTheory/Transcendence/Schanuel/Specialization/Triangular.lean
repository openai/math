module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic

import OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore

/-!
# Triangular normalization of a transverse arc

In the basis at the center, a holomorphic upper block-triangular change of frame gives a lower
block-unitriangular representative of the flag. The defining linear system is invertible near
the center because its operator there is the identity. Griffiths transversality then confines
the logarithmic derivative to the first block subdiagonal.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Arc

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

lemma Hol.coor {A : Arc ι} (h : A.Hol) : AnalyticAt ℂ A.coor 0 := by
  have han : AnalyticAt ℂ Ring.inverse (A.mat 0) :=
    analyticAt_inverse (A.basis 0)
  exact (han.comp h).congr (Eventually.of_forall fun z => Ring.inverse_unit (A.basis z))

/-- Invert an analytic family of endomorphisms through the identity
and evaluate on a fixed vector. -/
private lemma analytic_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {L : ℂ → E →L[ℂ] E} (han : AnalyticAt ℂ L 0) (hL : L 0 = 1) (v : E) :
    ∃ X : ℂ → E, AnalyticAt ℂ X 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), L z (X z) = v := by
  have hu0 : IsUnit (L 0) := hL ▸ isUnit_one
  have hi : AnalyticAt ℂ Ring.inverse (L 0) := analyticAt_inverse hu0.unit
  refine ⟨fun z => Ring.inverse (L z) v, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp (hi.comp han)
  · filter_upwards [han.continuousAt (Units.isOpen.mem_nhds hu0)] with z hz
    have hu : IsUnit (L z) := hz
    exact congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ hu)

private def up (d : ι → ℤ) : M →L[ℂ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun i j => if d i ≤ d j then x i j else 0
      map_add' := by
        intro x y
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply]
        split
        · rfl
        · rw [zero_add]
      map_smul' := by
        intro s x
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply]
        split
        · rfl
        · rw [smul_zero] }

private theorem fac_eq (d : ι → ℤ) {u b : M}
    (h : b + up d ((u - 1)*b) = 1) :
    ShiftGE (fun i => -d i) (fun i => -d i) 0 b ∧ ShiftGE d d 1 (u*b - 1) := by
  have he (i j) :
      b i j + (if d i ≤ d j then (u*b - b) i j else 0) = (1 : M) i j := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    exact congrArg (fun x => x i j) h
  constructor
  · intro i j hij
    dsimp only at hij
    specialize he i j
    rw [ite_eq_right (by omega), add_zero,
      Matrix.one_apply_ne (by rintro rfl; omega)] at he
    exact he
  · intro i j hij
    specialize he i j
    rw [ite_eq_left (by omega), Matrix.sub_apply, add_sub_cancel] at he
    rw [Matrix.sub_apply, he, sub_self]

/-- Local analytic LU factorization. `b` is upper triangular;
`u * b` is lower block-unitriangular. -/
lemma analytic_fac (d : ι → ℤ) {u : ℂ → M}
    (han : AnalyticAt ℂ u 0) (h0 : u 0 = 1) :
    ∃ b : ℂ → GL ι ℂ, b 0 = 1 ∧ AnalyticAt ℂ (fun z => (b z).val) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        ShiftGE (fun i => -d i) (fun i => -d i) 0 (b z).val ∧
        ShiftGE d d 1 (u z * (b z).val - 1) := by
  let A := (ContinuousLinearMap.compL ℂ M M M (up d)).comp
    (ContinuousLinearMap.mul ℂ M)
  let L (z : ℂ) := 1 + A (u z - 1)
  have hL : AnalyticAt ℂ L 0 :=
    analyticAt_const.add ((A.analyticAt _).comp (han.sub analyticAt_const))
  have hL0 : L 0 = 1 := by simp [L, h0]
  obtain ⟨c, hc, he⟩ := analytic_solve hL hL0 1
  have hc0 : c 0 = 1 := by
    have := he.self_of_nhds
    rw [hL0] at this
    exact this
  classical
  let b : ℂ → GL ι ℂ := fun z => if hz : IsUnit (c z) then hz.unit else 1
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), (b z).val = c z := by
    have hun : IsUnit (c 0) := hc0 ▸ isUnit_one
    filter_upwards [hc.continuousAt (Units.isOpen.mem_nhds hun)] with z hz
    change IsUnit (c z) at hz
    dsimp only [b]
    rw [dite_eq_left hz]
    rfl
  refine ⟨b, Units.ext (hb.self_of_nhds.trans hc0),
    hc.congr (hb.mono fun _ h => h.symm), ?_⟩
  filter_upwards [he, hb] with z hez hbz
  rw [hbz]
  exact fac_eq _ hez

omit [DecidableEq ι] in
private theorem deriv_support (d : ι → ℤ) (k : ℤ) {f : ℂ → M} {z : ℂ} {c : M}
    (hf : DifferentiableAt ℂ f z)
    (h : ∀ᶠ y in 𝓝 z, ShiftGE d d k (f y - c)) :
    ShiftGE d d k (deriv f z) := by
  intro i j hij
  let e := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hd := e.hasFDerivAt.comp_hasDerivAt z hf.hasDerivAt
  have hg : e ∘ f =ᶠ[𝓝 z] fun _ => c i j :=
    h.mono fun _ hy => sub_eq_zero.mp (hy hij)
  exact hd.unique ((hasDerivAt_const z (c i j)).congr_of_eventuallyEq hg)

private theorem gauge (d : ι → ℤ) {a b : ℂ → GL ι ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ (fun w => (a w).val) z)
    (hb : DifferentiableAt ℂ (fun w => (b w).val) z)
    (ht : ShiftGE d d (-1) ((a z)⁻¹.val * deriv (fun w => (a w).val) z))
    (hu : ∀ᶠ w in 𝓝 z, ShiftGE d d 0 (b w).val)
    (C : GL ι ℂ) :
    ShiftGE d d (-1) ((C * (a z * b z))⁻¹.val *
      deriv (fun w => C.val * ((a w).val * (b w).val)) z) := by
  erw [deriv_const_mul C.val (ha.fun_mul hb), deriv_fun_mul ha hb]
  rw [_root_.mul_inv_rev,
    GeneralLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹.val,
    Units.inv_mul, Matrix.one_mul]
  rw [_root_.mul_inv_rev, GeneralLinearGroup.coe_mul, Matrix.mul_assoc,
    Matrix.mul_add (a z)⁻¹.val,
    ← Matrix.mul_assoc (a z)⁻¹.val (a z).val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (a z)⁻¹.val]
  have huz := hu.self_of_nhds
  refine huz.inv.zero_mul ((ht.mul_zero huz).add ?_)
  exact (deriv_support d 0 (c := 0) hb (by simpa only [sub_zero])).down (by decide)

private theorem subdiag (d : ι → ℤ) {g : ℂ → GL ι ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ (fun w => (g w).val) z)
    (hl : ∀ᶠ w in 𝓝 z, ShiftGE d d 1 ((g w).val - 1))
    (ht : ShiftGE (fun i => -d i) (fun i => -d i) (-1)
      ((g z)⁻¹.val * deriv (fun w => (g w).val) z)) :
    ShiftHomog d d 1 ((g z)⁻¹.val * deriv (fun w => (g w).val) z) := by
  have hw : ShiftGE d d 0 (g z).val := by
    rw [← sub_add_cancel (g z).val 1]
    exact (hl.self_of_nhds.down (by decide)).add .one
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hw.inv.zero_mul (deriv_support _ _ hg hl) h
  · apply ht
    dsimp only
    omega

/-- Present a transverse arc in central coordinates as a horizontal
lower block-unitriangular arc, i.e., `g`, based at `1`, and with the
same flag steps after returning to ambient coordinates. -/
theorem Transverse.flatten {A : Arc ι} (h : A.Transverse) :
    ∃ g : ℂ → GL ι ℂ, g 0 = 1 ∧ AnalyticAt ℂ (fun z => (g z).val) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        ShiftGE (fun i => (A.degree i : ℤ)) (fun i => (A.degree i : ℤ)) 1 ((g z).val - 1) ∧
        ShiftHomog (fun i => (A.degree i : ℤ)) (fun i => (A.degree i : ℤ)) 1
          ((g z)⁻¹.val * deriv (fun w => (g w).val) z) ∧
        PreservesFlag A.degree A.degree (A.coor z * (A.mat 0 * (g z).val)) := by
  let C := (A.basis 0)⁻¹
  have ha : AnalyticAt ℂ A.mat 0 := h.1
  let d (i : ι) := (A.degree i : ℤ)
  obtain ⟨b, hb0, hb, hfac⟩ := analytic_fac d (u := fun z => C.val * A.mat z)
    (analyticAt_const.mul ha) (Units.inv_mul _)
  let g (z : ℂ) := C * (A.basis z * b z)
  have hg : AnalyticAt ℂ (fun z => (g z).val) 0 := analyticAt_const.mul (ha.mul hb)
  have hlo : ∀ᶠ z in 𝓝 (0 : ℂ), ShiftGE d d 1 ((g z).val - 1) := by
    filter_upwards [hfac] with z hz
    have hh := hz.2
    rw [Matrix.mul_assoc] at hh
    exact hh
  refine ⟨g, by simp [g, hb0, C], hg, ?_⟩
  filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt, hg.eventually_analyticAt,
    hfac.eventually_nhds, hlo.eventually_nhds, h.2] with z haz hbz hgz hu hl ht
  refine ⟨hl.self_of_nhds, subdiag d hgz.differentiableAt hl ?_, ?_⟩
  · exact gauge _ (a := A.basis) (b := b) haz.differentiableAt hbz.differentiableAt ht
      (hu.mono fun _ hh => hh.1) C
  · have he : ((A.basis z)⁻¹ * (A.basis 0 * g z)) = b z := by simp [g, C]
    have hup := hu.self_of_nhds.1
    rw [← he] at hup
    exact hup

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Arc

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-! ## Central frames -/

open Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    {F : Frame ι R} {G : Frame κ R} {M : Matrix κ ι R}

lemma twist_inj (F : Frame ι R) (G : Frame κ R) : Function.Injective (Twist F G) :=
  Function.LeftInverse.injective (g := fun X => G.mat * X * F.coor) (untwist F G)

lemma Central.toArrow (h : Central F G M) : Arrow F G M := by
  intro i j hij
  apply h
  dsimp only at hij ⊢
  omega

lemma Central.toWeight (h : Central F G M) (hf : F.SplitsWeights) (hg : G.SplitsWeights) :
    PreservesWeights F.degree G.degree M := by
  rw [← untwist F G M]
  exact (hg.mul_zero h.ge).mul_zero hf.coor

/-- A central map, split epimorphic as a matrix map, has a central section. -/
lemma Central.exists_right (h : Central F G M) {N : Matrix ι κ R} (hN : M * N = 1) :
    ∃ P, Central G F P ∧ M * P = 1 := by
  let f (i : ι) := (F.degree i : ℤ)
  let g (i : κ) := (G.degree i : ℤ)
  refine ⟨F.mat * shiftPart f g 0 (Twist G F N) * G.coor, ?_, twist_inj G G ?_⟩
  · unfold Central
    rw [twist_untwist]
    exact shiftHomog_shiftPart
  · rw [twist_mul G F G, twist_untwist, ← h.part_mul_left, ← twist_mul, hN,
      twist_one, shiftPart_zero_one]

/-- A central map, split monomorphic as a matrix map, has a central retraction. -/
lemma Central.exists_left (h : Central F G M) {N : Matrix ι κ R} (hN : N * M = 1) :
    ∃ P, Central G F P ∧ P * M = 1 := by
  let f (i : ι) := (F.degree i : ℤ)
  let g (i : κ) := (G.degree i : ℤ)
  refine ⟨F.mat * shiftPart f g 0 (Twist G F N) * G.coor, ?_, twist_inj F F ?_⟩
  · unfold Central
    rw [twist_untwist]
    exact shiftHomog_shiftPart
  · rw [twist_mul F G F, twist_untwist, ← h.part_mul_right, ← twist_mul, hN,
      twist_one, shiftPart_zero_one]

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame
