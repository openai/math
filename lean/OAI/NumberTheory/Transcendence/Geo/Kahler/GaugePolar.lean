module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarAPI
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
import OAI.NumberTheory.Transcendence.Geo.Betti.PurePieces
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Polarizations as maps of the universal Betti systems

Suppose the universal Weil gauge is polarized on single objects by
projective classes. Then the Lefschetz pairing gives a polarization
of systems to the expected Tate power. Indeed:

* all gauges scale the projective class by the Tate character
  (here assumed on projective line),
* hence are similitudes for that pairing by its construction from
  Lefschetz decomposition alone.

We pass from pure-dimensional to arbitrary smooth projective objects
using clopen decomposition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory Matrix Module
open Betti Cell Groups PSpace
open scoped ComplexOrder

variable {K : Type} [Field K] {s : K →+* ℂ} [HBFinite] {X Y : SchFT K}
  {i : ℤ} {n : Type} [Fintype n]

omit [HBFinite] in
private lemma posDef_dot {M : Matrix n n ℂ}
    (h : ∀ x : n → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ (M *ᵥ x)) : M.PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun _ => h _⟩
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [← inner_conj_symm (𝕜 := ℂ) (y := v), starRingEnd_self_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = _
  symm
  by_cases hv : v.ofLp = 0
  · simp [hv]
  exact Complex.conj_eq_iff_im.mpr (h _ hv).2.symm

variable [DecidableEq n]

namespace Gauge

/-- On unframed cohomology: equivariant bilinear form to the expected Tate power. -/
structure Polar (c : Gauge s) (X : SchFT K) (i : ℤ)
    (B : LinearMap.BilinForm ℂ (cohom ℂ (X.pt (Sp.pt s)) i)) : Prop where
  rational (x y) :
    B (extendH ℚ ℂ _ _ x) (extendH ℚ ℂ _ _ y) ∈ (algebraMap ℚ ℂ).range
  positive (x) : x ≠ 0 → 0 < B (conjH _ _ x) (c.ordinary X i x)
  equivariant (g : Gauge s) (x y) :
    B (g.ordinary X i x) (g.ordinary X i y) = g.chi ^ i * B x y

variable {c : Gauge s} {B : LinearMap.BilinForm ℂ (cohom ℂ (X.pt (Sp.pt s)) i)}

lemma Polar.isPolarization (h : Polar c X i B) (b : (single X).BBasis s i n) :
    ((single X).gsys s i b).IsPolarization c ((GSys.tate s).linePow (-i))
      (LinearMap.BilinForm.toMatrix (ordinaryBasis X s i b) B) := by
  let e := ordinaryBasis X s i b
  let M := LinearMap.BilinForm.toMatrix e B
  let T := ((single X).gsys s i b).T
  have act (g : Gauge s) :
      (T g).val = LinearMap.toMatrix e e (g.ordinary X i) :=
    (g.toMatrix_ordinary b).symm
  constructor
  · apply GSys.isHom_iff.mpr
    constructor
    · intro σ hσ
      ext j k
      change σ (M j k) = M j k
      unfold M e
      rw [LinearMap.BilinForm.toMatrix_apply, ordinaryBasis_apply, ordinaryBasis_apply]
      obtain ⟨q,hq⟩ := h.rational (singleB (Sp.pt s) ℚ i X (b j))
        (singleB (Sp.pt s) ℚ i X (b k))
      rw [← hq]
      exact hσ q
    intro g
    have he : (T g).valᵀ * M * (T g).val = (g.chi ^ i) • M := by
      have hc : B.comp (g.ordinary X i) (g.ordinary X i) = (g.chi ^ i) • B :=
        LinearMap.ext fun x => LinearMap.ext (h.equivariant g x)
      rw [act, ← LinearMap.BilinForm.toMatrix_comp, hc, map_smul]
    rw [RSys.lineTwist_T, RSys.linePow_T, RSys.dual_T, gl_smul_val, glDual_val, map_zpow,
      Units.val_zpow_eq_zpow_val, GSys.tate_gl1, _root_.inv_zpow, _root_.zpow_neg, inv_inv]
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]
  · apply posDef_dot
    have econj (x) : ⇑(e.repr (conjH _ _ x)) = star ⇑(e.repr x) := by
      change e.equivFun (conjH _ _ x) = star (e.equivFun x)
      obtain ⟨x,rfl⟩ := e.equivFun.symm.surjective x
      rw [LinearEquiv.apply_symm_apply]
      apply e.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply,
        Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smulₛₗ, ordinaryBasis_apply, conjH_extendH_rat]
      rfl
    intro v hv
    obtain ⟨x,rfl⟩ := e.equivFun.surjective v
    change 0 < star ⇑(e.repr x) ⬝ᵥ ((M * (T c).val) *ᵥ ⇑(e.repr x))
    rw [← econj, ← mulVec_mulVec, act, LinearMap.toMatrix_mulVec_repr,
      ← LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec]
    exact h.positive x ((map_ne_zero_iff _ e.equivFun.injective).mp hv)

lemma exists_polar_of_pull {κ : Type} [Finite κ] {Y : κ → SchFT K}
    (f : ∀ j, Y j ⟶ X)
    (hf : Function.Injective (fun x j => pullH ℂ ((f j).an (Sp.pt s)) i x))
    (h : ∀ j, ∃ B, Polar c (Y j) i B) :
    ∃ B, Polar c X i B := by
  cases nonempty_fintype κ
  choose B h using h
  let p j := pullH ℂ ((f j).an (Sp.pt s)) i
  refine ⟨∑ j, (B j).comp (p j) (p j), ?_, ?_, ?_⟩
  · intro x y
    simp only [LinearMap.sum_apply, LinearMap.BilinForm.comp_apply]
    refine sum_mem fun j _ => ?_
    rw [← extendH_pullH, ← extendH_pullH]
    apply (h j).rational
  · intro x hx
    have hp (j) : 0 ≤ (B j) (conjH _ _ (p j x)) (c.ordinary (Y j) i (p j x)) := by
      by_cases hj : p j x = 0
      · simp [hj]
      exact ((h j).positive _ hj).le
    have : ∃ j, p j x ≠ 0 := by
      by_contra! hz
      exact hx (hf (funext fun j => (hz j).trans (map_zero (p j)).symm))
    obtain ⟨j,hj⟩ := this
    simp only [LinearMap.sum_apply, LinearMap.BilinForm.comp_apply, p, ← conjH_pullH,
      ← c.ordinary_pull]
    exact Finset.sum_pos' (fun j _ => hp j) ⟨j,Finset.mem_univ _,(h j).positive _ hj⟩
  · intro g x y
    simp only [LinearMap.sum_apply, LinearMap.BilinForm.comp_apply, Finset.mul_sum, p,
      ← g.ordinary_pull]
    exact Finset.sum_congr rfl fun j _ => (h j).equivariant ..

end Gauge

lemma BaseGauge.projective_of_line {ι : Type} [Finite ι] (g : BaseGauge s)
    (hp : ProjectiveData (Sp.pt s))
    (h : ∀ x, g.ordinary (rel (Fin 2) _) 2 x = g.chi • x) (x) :
    g.ordinary (rel ι _) 2 x = g.chi • x := by
  refine hp.ext_projective _ _ fun e => ?_
  rw [← g.ordinary_pull, h, map_smul]

namespace Gauge

/-- Input for polarization of single projective cells.
`scale` is on all gauges, `projective` only uses the one representing Weil. -/
structure Polarizes (c : Gauge s) : Prop where
  scale {ι : Type} [Finite ι] (g : Gauge s) (x) :
    g.ordinary (rel ι _) 2 x = g.chi • x
  projective (ι : Type) [Finite ι] :
    ∃ x, ProjectivePolarizing (ι := ι) (Sp.pt s) (fun X i => c.ordinary X i) x

namespace Polarizes

variable {c : Gauge s} (h : c.Polarizes) {ι : Type} [Finite ι]
include h

lemma polar {d : ℕ} (x : cohom ℚ ((rel ι _).pt (Sp.pt s)) 2) (f : X ⟶ rel ι _)
    (hx : Polarizing d (pullH ℚ (f.an (Sp.pt s)) 2 x) (fun i => c.ordinary X i)) (i : ℤ) :
    Polar c X i (hx.formC i) where
  rational y z := ⟨hx.form i y z,(hx.formC_extend y z).symm⟩
  positive _ := hx.pos
  equivariant g := by
    apply hx.similitudeC hx _ (fun _ _ _ hi => g.ordinary_cup hi)
      (g.bijective_ordinary _ _) g.chi_ne_zero
    rw [extendH_pullH, g.ordinary_pull, h.scale, map_smul]

lemma richImage (f : X ⟶ Y) (e : Y ⟶ rel ι _) (d : ℕ)
    (hs : Smooth X.π) (hd : ∀ y, X.π.rdim y = d) (he : IsClosedImmersion (f ≫ e).hom) :
    RichImage s f d := by
  obtain ⟨_,hx⟩ := h.projective ι
  exact hx.richImage f e d hs hd he (c.ordinary_pull f)

variable (X) [Smooth X.π] [IsProjective X.π]

lemma exists_polar (i : ℤ) :
    ∃ B, Polar c X i B := by
  obtain ⟨ι,_,e,_⟩ := (isProjective_iff_rel X).mp inferInstance
  obtain ⟨κ,_,Y,f,_,_,_,dp,bj⟩ := exists_pure_pieces X
  obtain ⟨x,hx⟩ := h.projective ι
  apply exists_polar_of_pull f (bj _ _ _).1
  intro j
  obtain ⟨d,hd⟩ := dp j
  exact ⟨_,h.polar x (f j ≫ e) (hx _ _ d inferInstance hd (by
    change IsClosedImmersion ((f j).hom ≫ e.hom)
    infer_instance)) i⟩

lemma polarizable (i : ℤ) (b : (single X).BBasis s i n) :
    ((single X).gsys s i b).Polarizable c ((GSys.tate s).linePow (-i)) := by
  obtain ⟨_,hB⟩ := h.exists_polar X i
  exact ⟨_,hB.isPolarization b⟩

end Polarizes
end Gauge
end OAI.NumberTheory.Transcendence
