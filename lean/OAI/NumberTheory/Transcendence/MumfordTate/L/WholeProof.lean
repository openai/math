module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Whole
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit

import OAI.NumberTheory.Transcendence.Curves.Taylor.Analytic
import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy
import OAI.NumberTheory.Transcendence.Curves.Cover.Different
import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom

/-!
# Whole stations on a cover

For any whole marking, we obtain:
* good formal matrices in any normalization frame, thanks to integrality
  in the formal parameter at the cusp, and combined with arithmetic
  denominator boundedness;
* whole charts and the archimedean criterion, via the analytic finite
  covering map and the archimedean property of the markings;
* the specified jet identification in physical coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix Curves
open scoped LaurentSeries PowerSeries

variable {T F Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype Sh] [DecidableEq Sh]

open LaurentSeries in
public theorem MatricesTheorem.assemblyStep : MatricesTheorem where
  regular m b := by
    constructor
    · intro r
      ext i j : 1
      rw [Mark.D, map_apply, map_apply]
      have h := b.mulMat_idempotent (m.J_idem r) i j
      exact h.coe_regularPart
    · intro r i j
      rw [Mark.D, map_apply]
      exact psDenom_regularPart (Base.hasDenom_mulMat _ _ (m.J_denom r) _ i j)


/-! ## Base coefficients converge at the cusp -/

namespace Base

open LaurentSeries Polynomial

variable (B : Base)

lemma denom_ne (x : B.plane) :
    B.line.d.eval₂ (algebraMap ℚ ℂ) x ≠ 0 :=
  mt (B.line.mem_poles ..).mpr x.prop

abbrev eval (x : B.plane) : Sol (algebraMap ℚ ℂ) B.line.R :=
  B.line.eval _ x (B.denom_ne x).isUnit

lemma coeff_arch (x : B.plane) (hx : ‖(x:ℂ)‖ < B.cuspR) (a : B.line.R) :
    HasSumAt (mapHom (algebraMap ℚ ℂ) (algebraMap B.line.R ℚ⸨X⸩ a))
      x (B.eval x a) := by
  let f := (mapHom (algebraMap ℚ ℂ)).comp (algebraMap B.line.R ℚ⸨X⸩)
  let p := algebraMap ℚ[X] B.line.R
  let φ (q : ℚ[X]) (z : ℂ) := q.eval₂ (algebraMap ℚ ℂ) z
  have hp (q : ℚ[X]) :
      Represents (f (p q)) B.cuspR (φ q) := by
    intro z _ _
    rw [show φ q z = (q.map (algebraMap ℚ ℂ)).eval z from (eval_map ..).symm]
    unfold f p
    rw [RingHom.comp_apply, B.line.cusp_poly]
    have he : PowerSeries.map (algebraMap ℚ ℂ) q = ↑(q.map (algebraMap ℚ ℂ)) := by
      ext
      rw [PowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]
    rw [algebraMap_hahnSeries_apply, mapHom_coe, he]
    exact HasSumAt.polynomial ..

  obtain ⟨n,q,h⟩ := IsLocalization.Away.surj B.line.d a
  let r := B.line.d ^ n
  have he : a * p r = p q := by simpa only [r, map_pow] using h
  have hr : IsUnit (p r) := by simpa only [r, map_pow] using B.line.d_unit.pow n
  have hn (z : ℂ) (hz : z ∈ punctured B.cuspR) : φ r z ≠ 0 := by
    unfold φ r
    rw [eval₂_pow]
    exact pow_ne_zero _ (B.denom_ne ⟨z, B.plane_of_cusp (norm_pos_iff.mpr hz.1) hz.2.le⟩)
  have hf : f a = f (p q) * (f (p r))⁻¹ := by
    rw [← he, map_mul, mul_assoc, mul_inv_cancel₀ (hr.map f).ne_zero, mul_one]
  have hg (w) : B.eval x (p w) = φ w x := by rw [eval, Line.sol_poly, Line.eval_t]
  have ha : B.eval x a = φ q x * (φ r x)⁻¹ := by
    rw [← hg, ← hg, ← he, map_mul, mul_assoc,
      mul_inv_cancel₀ (hr.map (B.eval x)).ne_zero, mul_one]
  change HasSumAt (f a) x _
  rw [hf, ha]
  exact ((hp q).mul ((hp r).inv hn)) (B.ne_zero x) hx

variable {A : Cover B.line}
open Module

omit [Fintype Sh] [DecidableEq Sh] in
lemma splitting {x : B.plane} (e : Sh ≃ B.Fiber A x) :
    A.IsSplitting e :=
  (A.isSplitting (B.denom_ne x)).reindex e

def evalMatrix (b : Basis Sh B.line.R A) {x : B.plane}
    (e : Sh ≃ B.Fiber A x) : GL Sh ℂ where
  val := of fun s i => (e s).val (b i)
  inv := of fun i s => (e s).val (A.traceDual b i)
  val_inv := (B.splitting e).matrix_mul _
  inv_val := (B.splitting e).mul_matrix _

lemma eval_smul {x : B.plane} (s : B.Fiber A x) (c : B.line.R) (a : A) :
    s.val (c • a) = B.eval x c * s.val a := by
  rw [Algebra.smul_def, map_mul, A.fiber_algebraMap s (B.denom_ne x).isUnit]

open TensorProduct

lemma mulMat_expansion (b : Basis Sh B.line.R A) (v : A.Cusp) (i j) :
    Cover.Cusp.mulMat b v i j =
      ∑ k, v.coord A.basis k *
        algebraMap B.line.R ℚ⸨X⸩ (b.repr (A.basis k * b j) i) := by
  conv_lhs => rw [← v.sum_tmul_coord A.basis]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Cover.Cusp.mulMat_apply]
  change (_ ⊗ₜ _ * (1 : ℚ⸨X⸩) ⊗ₜ[B.line.R] b j : A.Cusp).coord _ _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Cover.Cusp.coord,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]

lemma mulMat_arch (b : Basis Sh B.line.R A) (v : A.Cusp) (x : B.plane)
    (hx : ‖(x:ℂ)‖ < B.cuspR) (e : Sh ≃ B.Fiber A x) (w : Sh → ℂ)
    (h : ∀ s, HasValue B v (e s) (w s)) (i j) :
    HasSumAt (mapHom (algebraMap ℚ ℂ) (Cover.Cusp.mulMat b v i j)) x
      (((B.evalMatrix b e)⁻¹.val * diagonal w * (B.evalMatrix b e).val) i j) := by
  obtain ⟨c, hc, -⟩ := h i
  have hw (s) : ∑ k, c k * (e s).val (A.basis k) = w s := by
    obtain ⟨c', hc', hs⟩ := h s
    rwa [show c = c' from funext fun k => (hc k).unique (hc' k)]
  let M := of fun i j => ∑ k, c k * B.eval x (b.repr (A.basis k * b j) i)
  let E := B.evalMatrix b e
  have hm : E.val * M = diagonal w * E.val := by
    ext s j
    rw [diagonal_mul, ← hw s, Finset.sum_mul, mul_apply]
    simp only [M, E, evalMatrix, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [mul_assoc, ← map_mul, ← b.sum_repr (A.basis k * b j)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [B.eval_smul, mul_comm, mul_assoc]
  rw [mul_assoc, ← hm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [B.mulMat_expansion, map_sum]
  simp only [M, of_apply]
  refine HasSumAt.sum _ fun k _ => ?_
  rw [map_mul]
  refine HasSumAt.mul ?_ (B.coeff_arch x hx _) (B.ne_zero x)
  rw [hasSumAt_mapHom]
  exact hc k


/-! ## Moderate growth, exponent independent of the cover -/

lemma evalMatrix_tame [Cover.SpectralKit] (b : A.Frame Sh) :
    ∃ c : ℝ, ∀ (x : B.plane) (e : Sh ≃ B.Fiber A x),
      BothLE (c * (max 1 ‖(x:ℂ)‖)^B.exponent / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
        (B.evalMatrix b.toBasis e) := by
  let g := Sum.elim b (A.traceDual b.toBasis)
  have hg (k) : B.line.d • g k ∈ A.W B.exponent := by
    cases k with
    | inl i =>
      rw [Algebra.smul_def]
      refine A.W_mono ?_ (Cover.mul_mem_W (A.polynomial_mem_W (f := B.line.d) (fun _ => le_rfl))
        (b.mem_W i))
      have := b.wt_le i; unfold exponent; omega
    | inr i =>
      refine A.W_mono ?_ (b.d_traceDual_W i)
      unfold exponent; omega
  let a (k) := A.spectral (algebraMap ℚ ℂ) (B.line.d • g k)
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddAbove
  refine ⟨Fintype.card Sh * max 0 c, fun x e => ?_⟩
  let d := B.line.d.eval₂ (algebraMap ℚ ℂ) (x:ℂ)
  let C := max 0 c * (max 1 ‖(x:ℂ)‖)^B.exponent / ‖d‖
  have hb (i k) : ‖(e i).val (g k)‖ ≤ C := by
    apply (le_div_iff₀ (norm_pos_iff.mpr (B.denom_ne x))).mpr
    have h := (Cover.SpectralKit.complex A _).growth (hg k) (e i).val
    rw [(e i).prop] at h
    have he : (e i).val (B.line.d • g k) = d * (e i).val (g k) := by
      rw [← IsScalarTower.algebraMap_smul B.line.R, B.eval_smul,
        eval, Line.sol_poly, Line.eval_t]
    rw [he, norm_mul] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((hc (Set.mem_range_self k)).trans (le_max_right 0 c)) (by positivity))

  rw [mul_assoc, mul_div_assoc]
  have hp : 0 ≤ C := by unfold C; positivity
  exact ⟨opNorm_le_card hp (fun i j => hb i (.inl j)),
    opNorm_le_card hp (fun i j => hb j (.inr i))⟩

end Base

/-! ## Anchor gauges -/

open scoped Kronecker Matrix.Norms.Operator

public lemma layout_intoJet_kron_one {B : Base} {P : Type} [Fintype P] [DecidableEq P]
    (m : ℕ) (u : B.plane → GL Sh ℂ) :
    layout (intoJet m (fun x => (u x).kronecker (1 : GL P ℂ))) = intoJet m u ⊗ₖ 1 := by
  rw [intoJet, layout_mul, layout_tensor_one]
  change layout (germJet m B.a (fun z => localMat u z ⊗ₖ 1)) * _ = _
  rw [layout_germJet_kron_one, ← mul_kronecker_mul, mul_one]
  rfl



lemma Base.along {B : Base} {A : Cover B.line} {x y : B.plane}
    (p : Path x y) (s : B.Fiber A x) :
    B.Along A p s (A.monodromy (.mk p) s) :=
  ⟨_, fun t => congrArg Subtype.val (A.proj_liftPath p s t)⟩

namespace Mark

variable {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}
  (m : Mark C n A) (b : A.Frame Sh) (e : Sh ≃ C.Sheet A)

def charts : Charts C n Sh where
  label s := m.label (e s)
  move p := (e.trans (A.monodromy p)).trans e.symm
  chart p := C.evalMatrix b.toBasis (e.trans (A.monodromy p))
  D r := (m.D b r).map (PowerSeries.map (algebraMap ℚ ℂ))

lemma move (p : C.Loop) (s : Sh) :
    e ((m.charts b e).move p s) = A.monodromy p (e s) := e.apply_symm_apply _

open LaurentSeries

set_option backward.isDefEq.respectTransparency.types false in
lemma valid (h : m.Regular b) : (m.charts b e).Valid where
  mon p s := by
    induction p using Quotient.inductionOn with
    | _ p =>
      change m.label _ = _
      rw [move]
      exact m.label_mon p _ _ (Base.along p _)
  trans p _ q s i := by
    change (A.monodromy _ (e _)).val _ = (A.monodromy _ (e _)).val _
    rw [move, A.monodromy_trans]
  analytic p s i := by
    change AnalyticAt ℂ (fun y =>
      (A.monodromy (p.trans (direct _ (toU _ y))) (e s)).val (b i)) _
    simp only [A.monodromy_trans]
    exact A.monodromy_analytic ..
  cusp r := by
    obtain ⟨δ, hδ, hr⟩ := m.J_arch r
    refine ⟨min δ C.cuspR, lt_min hδ C.cuspR_pos, fun x hx p hp i j => ?_⟩
    rw [← hasSumAt_coe]
    change HasSumAt (↑(PowerSeries.map (algebraMap ℚ ℂ) (m.D b r i j))) _ _
    rw [← mapHom_coe]
    have hm : (↑(m.D b r i j) : ℚ⸨X⸩) = _ :=
      congrArg (fun D : Matrix Sh Sh ℚ⸨X⸩ => D i j) (h.coe_D r)
    rw [hm]
    obtain ⟨hx1, hx2⟩ := lt_min_iff.mp hx
    exact C.mulMat_arch b.toBasis _ x hx2 (e.trans (A.monodromy (.mk p)))
      (fun s => if C.readMod (m.label (e s)) = r then 1 else 0)
      (fun s => hr x hx1 p hp (e s) _ (Base.along p _)) i j

open RCost

lemma sheet (k : ℕ) :
    intoJet k (m.charts b e).meter = sheetG b e k := by
  rw [intoJet, sheetG]
  congr 2
  ext s i : 1
  let p := A.directSection C.anchor (e s)
  change taylorSeries C.anchor.val (fun z => p z (b i)) = A.taylor _ _
  rw [A.taylorSeries_eq_taylor (p := p) _ (A.monodromy_analytic (e s))]
  · have hp : p C.anchor.val = (e s).val := by
      unfold p; rw [A.directSection_coe, direct_refl, A.monodromy_refl]; rfl
    rw [hp]
  · exact Filter.eventually_of_mem ((isOpen_U _).mem_nhds C.anchor.prop)
      (fun z hz => A.z_directSection (e s) hz)


lemma forward (k d i : ℕ) :
    intoJet k ((m.charts b e).phys d i) = physical b e k := by
  rw [physical, ← m.sheet, ← layout_intoJet_kron_one]
  rfl

theorem whole [Cover.SpectralKit] (h : m.Regular b) : Whole m b e (m.charts b e) where
  valid := m.valid b e h
  tame := by
    obtain ⟨c, hc⟩ := C.evalMatrix_tame b
    exact ⟨c,fun x => hc x _⟩
  label _ := rfl
  move p s := by rw [move]; exact Base.along ..
  track p := ⟨e.trans (A.monodromy (.mk p)), fun s => Base.along p (e s), fun _ _ => rfl⟩
  arch _ := rfl
  sheet := m.sheet b e
  forward := m.forward b e
  back k d i := by
    rw [← m.forward b e k d i]
    apply fromJet_mul_intoJet_self
    refine analyticAt_op_iff.mpr (fun s j =>
      (A.monodromy_analytic (e s.1) (b j.1)).mul ?_)
    exact analyticAt_const

end Mark

public theorem WholeTheorem.assemblyStep [Cover.SpectralKit] [MatricesTheorem] :
    WholeTheorem where
  charts m b e := ⟨_,m.whole b e (MatricesTheorem.regular m b)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.L
