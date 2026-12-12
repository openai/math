module

public import OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods.Spec
import OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods.SpecialLinear
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.NumberTheory.Transcendence.Groups.Lie.Subdirect
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods

open Groups Matrix
open Function (Injective Surjective Bijective)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : IntermediateField ℚ ℂ} {I : Type} [Fintype I] {N : I → FI}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL m ℂ)}

/-! ## Determinant calculation -/

open ZTangent

open Polynomial in
lemma det_deriv {V : Type} [Preaffine V] {f : V → Mat n} (hf : Regular f)
    {x : V} (hx : f x = 1) (D : ZTangent x) :
    D.eval (fun y => (f y).det) = (D.deriv f).trace := by
  -- Line in the same tangent direction.
  let A := D.deriv f
  have hr : Regular (fun t : ℂ => 1 + t • A) := by fun_prop
  have e : hf.dmapTo hx D = hr.dmapTo (by simp) (unitDir 0) := by
    apply (matrixEquiv _).injective
    rw [matrixEquiv_apply, matrixEquiv_apply,
        dmapTo_deriv _ _ _ regular_id.vMatrix, dmapTo_deriv _ _ _ regular_id.vMatrix]
    exact (unitDir_deriv_line 0 1 A).symm
  rw [← hf.dmapTo_eval hx D regular_id'.matrix_det, e,
      hr.dmapTo_eval _ _ regular_id'.matrix_det]
  -- As in Exponential.Flow.Plane.DetExp
  let p := det (1 + (X : Polynomial ℂ) • A.map C)
  have hp : (fun t => p.eval t) = fun t : ℂ => det (1 + t • A) := by
    ext t
    simp [p, eval_det, ← smul_eq_mul_diagonal]
  rw [← hp, unitDir_eval_poly]
  exact derivative_det_one_add_X_smul A

section One

variable (r : G →* GL n ℂ) (hr : Regular r)

def scalarMap : lieOf G →ₗ[ℂ] ℂ :=
  (traceLinearMap n ℂ ℂ).comp (lieMatrixMap r hr).toLinearMap

lemma scalar_lie (X Y : lieOf G) : scalarMap r hr ⁅X, Y⁆ = 0 := by
  change (lieMatrixMap r hr _).trace = 0
  rw [LieHom.map_lie, LieAlgebra.matrix_trace_commutator_zero]

def dr : G →* ℂˣ := GeneralLinearGroup.det.comp r

include hr in
lemma reg_dr : Regular (dr r) := hr.gl_det

lemma scalar_eval (D : ZTangent (1 : G)) :
    scalarMap r hr (tangentLie G D) = D.eval (fun g => (dr r g).val) := by
  change (lieMatrixMap r hr _).trace = D.eval (fun g => (r g).val.det)
  rw [lieMatrixMap_tangentLie, det_deriv hr.units_val (by simp)]

variable {d : GK K → G}

variable (hG : ZClosed (G : Set (GL m ℂ)))
include hG

include hr in
lemma closure_le :
    zClosure (Set.range fun g => r (d g)) ⊆ (r.range : Set (GL n ℂ)) := by
  have := hG.affine_subgroup
  refine zClosure_minimal ?_ hr.zClosed_monoidHom_range
  rintro _ ⟨g, rfl⟩
  exact ⟨_, rfl⟩

variable [TangentTheory]

lemma scalar_surj (hf : FullDet (fun g => r (d g))) : Surjective (scalarMap r hr) := by
  have := hG.affine_subgroup
  have hs : Surjective (dr r) := by
    intro u
    obtain ⟨x, hx, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := closure_le r hr hG hx
    exact ⟨_, rfl⟩
  intro z
  obtain ⟨D, hD⟩ := TangentTheory.dmap_surjective (dr r) (reg_dr r hr) hs
    ((unitsEquiv 1).symm z)
  refine ⟨tangentLie G D, ?_⟩
  rw [scalar_eval, ← (reg_dr r hr).dmapTo_eval (map_one (dr r)) D regular_units_val,
      hD, ← unitsEquiv_apply, LinearEquiv.apply_symm_apply]

lemma le_range (hl : Large (fun g => r (d g))) :
    sl n ≤ (lieMatrixMap r hr).range := by
  rw [hG.lieAPI.range_lieMatrixMap]
  refine sl_le_lie _ fun i j hij => ?_
  let f (t : ℂ) : GL n ℂ := {
    val := transvection i j t
    inv := transvection i j (-t)
    val_inv := by simp [transvection_mul_transvection_same i j hij]
    inv_val := by simp [transvection_mul_transvection_same i j hij]
  }
  have eq (t : ℂ) : (f t).val = 1 + t • e i j := by
    simp [f, transvection, e, smul_single]
  have h : Regular (fun t => (f t).val) := by simp_rw [eq]; fun_prop
  have h' : Regular f := regular_units_iff.mpr ⟨h, h.comp regular_id'.neg⟩
  have hm (t) : f t ∈ r.range :=
    closure_le r hr hG (hl _ (det_transvection_of_ne _ _ hij _))
  have h0 : f 0 = 1 := Units.ext (by simp [eq])
  have := deriv_mem_lieOf h' hm h0 (unitDir 0)
  rwa [deriv_congr _ eq, unitDir_deriv_line] at this

variable [Nonempty n]

def simpleMap : lieOf G →ₗ⁅ℂ⁆ sl n := slim.comp (lieMatrixMap r hr)

lemma simple_surj (hl : Large (fun g => r (d g))) : Surjective (simpleMap r hr) := by
  intro Y
  obtain ⟨X, hX⟩ := le_range r hr hG hl Y.prop
  exact ⟨X, (congrArg slim hX).trans (slim_id Y)⟩

omit hG [TangentTheory] in
lemma simple_conj (g : G) (X : lieOf G) :
    (r g).val * (simpleMap r hr X).val =
      (simpleMap r hr (lieConj g X)).val * (r g).val := by
  simp only [simpleMap, LieHom.comp_apply, slim_val, lieMatrixMap_conj]
  rw [trace_mul_comm _ ((r g)⁻¹).val, Units.inv_mul_cancel_left]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Units.inv_mul_cancel_right]

omit hG [TangentTheory] in
lemma detect (X : lieOf G) :
    lieMatrixMap r hr X = 0 ↔ scalarMap r hr X = 0 ∧ simpleMap r hr X = 0 := by
  change _ ↔ (lieMatrixMap r hr X).trace = 0 ∧ slim (lieMatrixMap r hr X) = 0
  exact ⟨fun h => by simp [h], fun h => by rw [← slim_mem (mem_sl.mpr h.1), h.2]; rfl⟩

end One

lemma scalar_ker {m' : Type} [DecidableEq m'] [Fintype m']
    {r : G →* GL n ℂ} {s : G →* GL m' ℂ}
    (hr : Regular r) (hs : Regular s)
    {d : GK K → G} (hd : zClosure (Set.range d) = Set.univ)
    (rel : RelatedDet (fun g => r (d g)) (fun g => s (d g))) (X : lieOf G) :
    scalarMap s hs X = 0 → scalarMap r hr X = 0 := by
  obtain ⟨w, hw⟩ := rel
  let a (g : G) := dr s g ^ w
  let f (g : G) := dr r g / a g
  let S := Set.range (fun g => f (d g))
  change S.Finite at hw
  have ha : Regular a := (reg_dr s hs).zpow w
  have hf : Regular f := (reg_dr r hr).div ha
  have sub : zClosure (Set.range d) ⊆ f ⁻¹' S :=
    zClosure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      ((zClosed_of_finite hw).preimage hf)
  rw [hd] at sub
  have u : ZOpen (f ⁻¹' (S \ {1}))ᶜ :=
    ((zClosed_of_finite hw.sdiff).preimage hf).compl
  obtain ⟨D, rfl⟩ := (tangentLie G).surjective X
  rw [scalar_eval, scalar_eval]
  intro h
  rw [D.eval_eq_of_local (reg_dr r hr).units_val ha.units_val u (by simp [f, a])]
  · simp only [a, Units.val_zpow_eq_zpow_val]
    rw [D.eval_zpow_at_one (reg_dr s hs) (map_one _), h, zero_mul]
  · intro x hx
    exact congrArg Units.val (div_eq_one.mp (show f x = 1 from
      by_contra fun hn => hx ⟨sub trivial, hn⟩))

/-! ## Joint surjectivity

Variant of LieHom.exists_graph allowing a trivial and an abelian factor.
-/

open LieAlgebra in
lemma subdirect {L : Type} [LieRing L] [LieAlgebra ℂ L] {A : I → Type}
    [∀ i, LieRing (A i)] [∀ i, LieAlgebra ℂ (A i)]
    (t : I) [Subsingleton (A t)] (hsimp : ∀ i, i ≠ t → IsSimple ℂ (A i))
    (l : L →ₗ[ℂ] ℂ) (hl : ∀ X Y : L, l ⁅X, Y⁆ = 0) (hl' : Surjective l)
    (s : ∀ i, L →ₗ⁅ℂ⁆ A i) (hs : ∀ i, i ≠ t → Surjective (s i))
    (sep : ∀ i k, i ≠ t → k ≠ t → i ≠ k →
      ∀ φ : A i ≃ₗ⁅ℂ⁆ A k, ¬ ∀ X, φ (s i X) = s k X) :
    Surjective (fun X => (l X, fun i => s i X)) := by
  classical
  let J : LieIdeal ℂ L := ⟨l.ker, fun _ => hl _ _⟩
  have single (i) (u : A i) : ∃ X, l X = 0 ∧ s i X = u ∧ ∀ j, j ≠ i → s j X = 0 := by
    by_cases hi : i = t
    · subst i
      exact ⟨0, map_zero _, Subsingleton.elim .., fun _ _ => map_zero _⟩
    have := hsimp i hi
    have hp := LieHom.infPrime_ker (hs i hi)
    let S := Finset.univ.erase i
    let k (j) := (s j).ker
    have hn : ¬ J ⊓ S.inf k ≤ (s i).ker := by
      intro h
      rcases hp.inf_le.mp h with ha|ha
      · apply IsSimple.non_abelian ℂ (L := A i)
        constructor
        intro a b
        obtain ⟨X, rfl⟩ := hs i hi a
        obtain ⟨Y, rfl⟩ := hs i hi b
        rw [← LieHom.map_lie]
        exact LieHom.mem_ker.mp (ha (show ⁅X, Y⁆ ∈ J from hl _ _))
      obtain ⟨j, hj, hle⟩ := hp.finset_inf_le.mp ha
      by_cases hjt : j = t
      · subst j
        exact hp.ne_top (top_unique fun _ _ => hle (LieHom.mem_ker.mpr (Subsingleton.elim ..)))
      have := hsimp j hjt
      obtain ⟨φ, hφ⟩ := LieHom.exists_equiv_of_ker_le (hs j hjt) (hs i hi) hle
      exact sep j i hjt hi (Finset.mem_erase.mp hj).1 φ hφ
    obtain ⟨X, ⟨hJ, hS⟩, he⟩ := LieHom.surjOn_ideal (hs i hi) hn u
    exact ⟨X, hJ, he, fun j hj => LieHom.mem_ker.mp
      (Finset.inf_le (f := k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hS)⟩
  rintro ⟨z, a⟩
  obtain ⟨X, rfl⟩ := hl' z
  choose Y h0 he hi using fun i => single i (a i - s i X)
  refine ⟨(∑ i, Y i) + X, Prod.ext (by simp [h0]) (funext fun i => ?_)⟩
  dsimp
  rw [map_add, map_sum, Fintype.sum_eq_single i, he, sub_add_cancel]
  exact fun j hj => hi _ _ hj.symm

section Family

variable (hG : ZClosed (G : Set (GL m ℂ)))
    {d : GK K → G} (hd : zClosure (Set.range d) = Set.univ)
    {r : ∀ i, G →* GL (N i) ℂ} (hr : ∀ i, Regular (r i))
    {t : I} (h : Independent (N := N) (fun i g => r i (d g)) t)

variable [∀ i, Nonempty (N i)]

def tester (t : I) : lieOf G →ₗ[ℂ] (ℂ × ∀ i, sl (N i)) :=
  (scalarMap _ (hr t)).prod (LinearMap.pi fun i => (simpleMap _ (hr i)).toLinearMap)

include hG h in
lemma test_surj [TangentTheory] : Surjective (tester hr t) := by
  have : Subsingleton (sl (N t)) := Module.finrank_zero_iff (R := ℂ) |>.mp (by
    have hm := dim_sl (N t)
    rw [h.line, one_pow] at hm
    exact Nat.add_left_cancel hm)
  have hs (i) (hi : i ≠ t) := simple_surj _ (hr i) hG (h.large _ hi)
  refine subdirect t ?_ _ (scalar_lie _ (hr t)) (scalar_surj _ (hr t) hG h.infinite_det)
    (fun i => simpleMap _ (hr i)) hs ?_
  · intro i hi
    have : Nontrivial (N i) := ⟨Fintype.one_lt_card_iff.mp (h.rank _ hi)⟩
    exact simple
  intro i k hi hk hik φ hφ
  obtain ⟨no, no'⟩ := h.separate _ _ hi hk hik
  have hc := graph_consequence (fun g => r i (d g)) (fun g => r k (d g)) φ
  obtain ⟨f, hf, he|he⟩ := hc (by
    intro g Z
    obtain ⟨X, rfl⟩ := hs i hi Z
    refine ⟨_, simple_conj _ (hr i) _ _, ?_⟩
    rw [hφ, hφ]
    exact simple_conj ..)
  · exact no ⟨_, hf, he⟩
  · exact no' ⟨_, hf, he⟩

include hd h in
omit [Fintype I] in
lemma test_zero (X : lieOf G) :
    tester hr t X = 0 ↔ ∀ i, lieMatrixMap _ (hr i) X = 0 := by
  simp_rw [detect]
  constructor
  · intro hz i
    have ht : scalarMap _ (hr t) X = 0 := congrArg Prod.fst hz
    refine ⟨?_, congrArg (fun x => x.2 i) hz⟩
    by_cases hit : i = t
    · subst i; exact ht
    exact scalar_ker (hr i) (hr t) hd (h.det _ hit) _ ht
  · exact fun hx => Prod.ext (hx t).1 (funext fun i => (hx i).2)

include hd h in
omit [Fintype I] in
lemma ker_eq :
    ((tester hr t).comp (tangentLie G).toLinearMap).ker =
      ((regular_monoidHom_pi hr).dmapTo (map_one (MonoidHom.pi r))).ker := by
  let F := (regular_monoidHom_pi hr).dmapTo (map_one (MonoidHom.pi r))
  ext D
  change tester hr t (tangentLie G D) = 0 ↔ F D = 0
  rw [test_zero hd hr h]
  have e (i : I) :
      glEquiv _ ((regular_apply i).dmap _ (F D)) =
        lieMatrixMap _ (hr i) (tangentLie G D) := by
    unfold F
    rw [Regular.dmapTo_dmapTo, glEquiv_apply, lieMatrixMap_tangentLie,
        dmapTo_deriv _ _ _ regular_units_val.vMatrix]
    rfl
  simp_rw [← e]
  constructor
  · intro hs
    exact ZTangent.ext_pi fun i => (glEquiv _).injective (by rw [hs, map_zero, map_zero])
  · intro h i
    rw [h, map_zero, map_zero]

lemma finrank_test :
    Module.finrank ℂ (ℂ × ∀ i, sl (N i)) =
      1 + ∑ i, (Fintype.card (N i) ^ 2 - 1) := by
  simp_rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    ← dim_sl, Nat.add_sub_cancel_left]

end Family

public theorem DimensionClaim.assemblyStep : DimensionClaim := by
  intro K I _ N m _ _ G hG d hd r hr t h
  have (i : I) : Nonempty (N i) := by
    apply Fintype.card_pos_iff.mp
    by_cases hi : i = t
    · rw [hi, h.line]; exact Nat.zero_lt_one
    exact lt_of_lt_of_le (by decide) (h.rank _ hi)
  have := hG.affine_subgroup
  have := TangentTheory.assemblyStep
  have a := ((tester hr t).comp (tangentLie G).toLinearMap).finrank_range_add_finrank_ker
  have b :=
    ((regular_monoidHom_pi hr).dmapTo (map_one (MonoidHom.pi r))).finrank_range_add_finrank_ker
  have sur : Surjective ((tester hr t).comp (tangentLie G).toLinearMap) :=
    (test_surj hG hr h).comp (tangentLie G).surjective
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_test, ker_eq hd hr h] at a
  rw [Regular.rank_eq_zdim] at b
  · exact Nat.add_right_cancel (b.trans a.symm)
  · exact fun g => ⟨(MonoidHom.pi r g * ·), regular_const.mul regular_id',
      fun x => (map_mul _ _ _).symm⟩

end OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods
