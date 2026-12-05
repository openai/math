module
public import OAI.Yamabe.Uhlenbeck.JetCalculus
import OAI.Yamabe.Uhlenbeck.RadialFlat
import OAI.Yamabe.Uhlenbeck.RadialFormula
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Wedge
import OAI.Yamabe.Manifolds.Lie.Bracket

namespace OAI

/-! Curvature in local gauge calculus; commutator and Bianchi identities. -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.RadialGauge

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {P : Bundle E4 G} {A : Connection E4 G} {s t : Set E4} {x : E4}
  {ρ : G →G (V ≃L[ℝ] V)} {v v' : E4 → V}
  {X Y Z : E4 → E4}

open Calculus

/-! ### Curvature formula in Cartesian coordinates -/

omit [CompleteSpace V] in
private theorem dr_of1 (f : E4 → E4 →L[ℝ] V) (x a b : E4) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (f y)) univ x ![a, b] =
      fderiv ℝ f x a b - fderiv ℝ f x b a := by
  rw [exteriorDerivativeWithin, tb, diffWithin_selfModel, fderivWithin_univ]
  let L : (E4 →L[ℝ] V) ≃L[ℝ] Alternating E4 V 1 := Alternating.equiv1.toContinuousLinearEquiv
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (L ∘ f) x) ![a, b] = _
  rw [L.comp_fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • fderiv ℝ f x a b + (-1 : ℤ) ^ 1 • fderiv ℝ f x b a = _
  simp [sub_eq_add_neg]

private theorem bracket (l : E4 →L[ℝ] Lie G) (a b : E4) :
    ((2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (Alternating.of1 l) (Alternating.of1 l)) ![a, b] =
      Lie.ad G (l a) (l b) := by
  have skew : Lie.ad G (l b) (l a) = - Lie.ad G (l a) (l b) := Lie.ad_skew ..
  rw [ContinuousAlternatingMap.smul_apply, Alternating.wedge_one_one, Alternating.to1_of1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, skew, sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem one_curvature (A : Connection E4 G) (x a b : E4) :
    (1 : Bundle E4 G).curvatureWithin A univ x ![a, b] = Formula.curvature (Lie.ad G) A x a b := by
  rw [Bundle.one_curvatureWithin, ContinuousAlternatingMap.add_apply, dr_of1, bracket, Formula.curvature]

theorem RegularConnection.curvature_framed (hn : RegularConnection P A s) {g : E4 → G}
    (hg : P.SmoothFrameOn ⊤ g s) (hx : x ∈ s) (a b : E4) :
    Lie.Ad G ((g x)⁻¹) (P.curvature A x ![a, b]) =
      fderiv ℝ (P.potential g A) x a b - fderiv ℝ (P.potential g A) x b a
      + Lie.ad G (P.potential g A x a) (P.potential g A x b) := by
  have h := Bundle.curvatureWithin_potentialWithin (mem_univ x) univ_ud ((bundle_regularWithin_univ hn hx).of_le le_top)
    ((smoothConnectionWithin_univ hn hx).of_le le_top) ((frame_smoothWithin_univ hn.op hg hx).of_le le_top)
  rw [map_inv]
  exact (DFunLike.congr_fun h.symm ![a, b]).trans (one_curvature _ x a b)

theorem RegularConnection.curvature_field_sec (hn : RegularConnection P A s)
    (hX : ContDiffOn ℝ ∞ X s) (hY : ContDiffOn ℝ ∞ Y s) :
    SmoothSection P (Lie.Ad G) (fun x => P.curvature A x ![X x, Y x]) s := by
  intro x hx
  obtain ⟨t, hts, ht, hxt, g, hg, _⟩ := hn.normal_frame hx
  have hnt := hn.mono ht hts
  have ha := hnt.pot_smooth hg
  have hd := ha.fderiv_of_isOpen ht (m := ∞) (by simp)
  have hXt := hX.mono hts
  have hYt := hY.mono hts
  exact vw_of_frame ht hg hxt
    (((((hd.clm_apply hXt).clm_apply hYt).sub ((hd.clm_apply hYt).clm_apply hXt)).add
      (((Lie.ad G).contDiff.comp_contDiffOn (ha.clm_apply hXt)).clm_apply
        (ha.clm_apply hYt))).congr (fun _ hy => hnt.curvature_framed hg hy _ _))

theorem RegularConnection.curvatureComponents_sec (hn : RegularConnection P A s) (i j : Fin 4) :
    SmoothSection P (Lie.Ad G) (curvatureComponents P A i j) s :=
  hn.curvature_field_sec contDiffOn_const contDiffOn_const

omit [CompleteSpace V] in
private theorem alt_sum (α : Alternating E4 V 2) (a b : E4) :
    α ![a, b] = ∑ i, ∑ j, a i • b j • α ![E4.basis i, E4.basis j] := by
  let L : E4 →L[ℝ] E4 →L[ℝ] V :=
    Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp α.curryLeft
  have eq (u v : E4) : α ![u, v] = L u v := by
    change _ = α (Fin.cons u (fun _ => v))
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [eq]
  conv =>
    lhs
    rw [← E4.sum_smul_basis a]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    rw [← E4.sum_smul_basis b]
  simp only [map_sum, map_smul, Finset.smul_sum]

theorem curvature_eq_sum (P : Bundle E4 G) (A : Connection E4 G) (x a b : E4) :
    P.curvature A x ![a, b] = ∑ i, ∑ j, a i • b j • curvatureComponents P A i j x :=
  alt_sum (P.curvature A x) a b

/-! ### Calculation at a normal point -/

private structure NormalFrame (P : Bundle E4 G) (A : Connection E4 G) (s : Set E4)
    (g : E4 → G) (x : E4) : Prop where
  regularConnection : RegularConnection P A s
  mem : x ∈ s
  frame : P.SmoothFrameOn ⊤ g s
  one : g x = 1
  zero : P.potential g A x = 0

private theorem get_normal (hn : RegularConnection P A s) (hx : x ∈ s) :
    ∃ t ⊆ s, ∃ g, NormalFrame P A t g x := by
  obtain ⟨t, hts, ht, hxt, g, hg, hxg, ha⟩ := hn.normal_frame hx
  exact ⟨t, hts, g, hn.mono ht hts, hxt, hg, hxg, ha⟩

namespace NormalFrame

variable {g : E4 → G}

private theorem nhds (h : NormalFrame P A s g x) : s ∈ 𝓝 x := h.regularConnection.op.mem_nhds h.mem

private theorem smooth (h : NormalFrame P A s g x) : ContDiffAt ℝ ∞ (P.potential g A) x :=
  (h.regularConnection.pot_smooth h.frame).contDiffAt h.nhds

private theorem first (h : NormalFrame P A s g x) (hv : SmoothSection P ρ v s) (a : E4) :
    covariantDeriv P A ρ a v x = fderiv ℝ (fun y => ρ ((g y)⁻¹) (v y)) x a := by
  have e := covariantDeriv_framed h.regularConnection hv h.frame h.mem a
  rw [h.zero, zero_apply, map_zero, zero_apply, add_zero, h.one, inv_one, map_one] at e
  exact e

private theorem second (h : NormalFrame P A s g x) (hv : SmoothSection P ρ v s)
    (hY : ContDiffOn ℝ ∞ Y s) (a : E4) :
    covariantDeriv P A ρ a (fun y => covariantDeriv P A ρ (Y y) v y) x =
      fderiv ℝ (fun y => Formula.cov ρ.dLie (P.potential g A)
        (fun z => ρ ((g z)⁻¹) (v z)) y (Y y)) x a := by
  rw [h.first (hv.covariantDeriv_field_sec h.regularConnection hY)]
  apply DFunLike.congr_fun
  apply EventuallyEq.fderiv_eq
  filter_upwards [h.nhds] with _ hy
  exact covariantDeriv_framed h.regularConnection hv h.frame hy _

private theorem curvature (h : NormalFrame P A s g x) (a b : E4) :
    P.curvature A x ![a, b] = Formula.curvature (Lie.ad G) (P.potential g A) x a b := by
  have e := h.regularConnection.curvature_framed h.frame h.mem a b
  rw [h.one, inv_one, map_one] at e
  exact e

private theorem covariantDeriv_curvature (h : NormalFrame P A s g x) (hY : ContDiffOn ℝ ∞ Y s)
    (hZ : ContDiffOn ℝ ∞ Z s) (a : E4) :
    covariantDeriv P A (Lie.Ad G) a (fun y => P.curvature A y ![Y y, Z y]) x =
      fderiv ℝ (fun y => Formula.curvature (Lie.ad G) (P.potential g A) y (Y y) (Z y)) x a := by
  rw [h.first (h.regularConnection.curvature_field_sec hY hZ)]
  apply DFunLike.congr_fun
  apply EventuallyEq.fderiv_eq
  filter_upwards [h.nhds] with _ hy
  exact h.regularConnection.curvature_framed h.frame hy _ _

end NormalFrame

theorem covariantDeriv_comm_field (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hX : ContDiffOn ℝ ∞ X s) (hY : ContDiffOn ℝ ∞ Y s) (hx : x ∈ s) :
    covariantDeriv P A ρ (X x) (fun y => covariantDeriv P A ρ (Y y) v y) x -
        covariantDeriv P A ρ (Y x) (fun y => covariantDeriv P A ρ (X y) v y) x =
      ρ.dLie (P.curvature A x ![X x, Y x]) (v x)
      + covariantDeriv P A ρ (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) v x := by
  obtain ⟨t, ht, g, h⟩ := get_normal hn hx
  have hvt := hv.mono ht
  have hw := (hvt.framed_smooth h.regularConnection h.frame).contDiffAt h.nhds
  rw [h.second hvt (hY.mono ht), h.second hvt (hX.mono ht),
    h.curvature, h.first hvt]
  refine (Formula.comm (Lie.ad G) ρ.dLie h.smooth h.zero hw
    (hX.contDiffAt (hn.op.mem_nhds hx)) (hY.contDiffAt (hn.op.mem_nhds hx))).trans ?_
  rw [h.one, inv_one, map_one]
  rfl

theorem covariantDeriv_comm (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hx : x ∈ s) (a b : E4) :
    covariantDeriv P A ρ a (covariantDeriv P A ρ b v) x - covariantDeriv P A ρ b (covariantDeriv P A ρ a v) x =
      ρ.dLie (P.curvature A x ![a, b]) (v x) := by
  simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero, covariantDeriv_zero_left, add_zero]
    using covariantDeriv_comm_field (X := fun _ => a) (Y := fun _ => b)
      hn hv contDiffOn_const contDiffOn_const hx

theorem dv_comm (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s) (hx : x ∈ s)
    (i j : Fin 4) :
    dv P A ρ i (dv P A ρ j v) x - dv P A ρ j (dv P A ρ i v) x =
      ρ.dLie (curvatureComponents P A i j x) (v x) :=
  covariantDeriv_comm hn hv hx (E4.basis i) (E4.basis j)

theorem dv_covariantDeriv_comm (hn : RegularConnection P A s) (hv : SmoothSection P ρ v s)
    (hX : ContDiffOn ℝ ∞ X s) (hx : x ∈ s) (i : Fin 4) :
    dv P A ρ i (fun y => covariantDeriv P A ρ (X y) v y) x - covariantDeriv P A ρ (X x) (dv P A ρ i v) x =
      ρ.dLie (P.curvature A x ![E4.basis i, X x]) (v x)
      + covariantDeriv P A ρ (fderiv ℝ X x (E4.basis i)) v x := by
  refine (covariantDeriv_comm_field (X := fun _ => E4.basis i) hn hv contDiffOn_const hX hx).trans ?_
  rw [fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]

theorem covariantDeriv_bianchi_field (hn : RegularConnection P A s)
    (hX : ContDiffOn ℝ ∞ X s) (hY : ContDiffOn ℝ ∞ Y s)
    (hZ : ContDiffOn ℝ ∞ Z s) (hx : x ∈ s) :
    covariantDeriv P A (Lie.Ad G) (X x) (fun y => P.curvature A y ![Y y, Z y]) x +
        covariantDeriv P A (Lie.Ad G) (Y x) (fun y => P.curvature A y ![Z y, X y]) x +
        covariantDeriv P A (Lie.Ad G) (Z x) (fun y => P.curvature A y ![X y, Y y]) x =
      P.curvature A x ![fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x), Z x] +
        P.curvature A x ![fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x), X x] +
        P.curvature A x ![fderiv ℝ X x (Z x) - fderiv ℝ Z x (X x), Y x] := by
  obtain ⟨t, ht, g, h⟩ := get_normal hn hx
  rw [h.covariantDeriv_curvature (hY.mono ht) (hZ.mono ht), h.covariantDeriv_curvature (hZ.mono ht) (hX.mono ht),
    h.covariantDeriv_curvature (hX.mono ht) (hY.mono ht), h.curvature, h.curvature, h.curvature]
  have mem := hn.op.mem_nhds hx
  exact Formula.bianchi _ h.smooth h.zero
    (hX.contDiffAt mem) (hY.contDiffAt mem) (hZ.contDiffAt mem)

end Yamabe.Uhlenbeck.RadialGauge

end
end OAI
