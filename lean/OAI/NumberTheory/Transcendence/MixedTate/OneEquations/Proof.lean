module

public import OAI.NumberTheory.Transcendence.MixedTate.OneEquations.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.More
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RSpec
import OAI.NumberTheory.Transcendence.MumfordTate.G.Relations
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line
import OAI.NumberTheory.Transcendence.Groups.Hodge.System
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Moment
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI

/-!
# Hodge equations

For a mixed Hodge structure with F¹ = 0, find a Hodge tensor whose
stabilizer is MT. Two Chevalley arguments: in a positive tensor
construction, respectively in the dual of such a construction. The
corresponding lines have Hodge types of weakly opposite signs; combine.

For the 1-motivic application, use genericity plus MT identification, the
prior Cartier-based ideal theorem for vector equations, and linearization à
la `Groups.RSys.TannakaPoint` for a strong statement on subspace equations.
-/

namespace OAI.NumberTheory.Transcendence.MixedTate.OneEquations

open Matrix Groups Groups.RSys

variable {n : Type} [DecidableEq n] [Fintype n]

/-! ## Effective (homological convention) mixed Hodge structures -/

section

/-- Existence of a Chevalley line of type (a,a). For the stabilizer test
we record only the implication towards membership; that suffices below. -/
private def Line (M : MHS n) (a : ℤ) : Prop :=
  ∃ (e : TensorExpr) (v : e.idx n → ℂ),
    IsRationalPoint ℚ v ∧ v ≠ 0 ∧
    (∀ t, (e.eval (M.action t)).val *ᵥ v = hodgeChar (a, a) t • v) ∧
    ∀ g, (e.eval g).val *ᵥ v ∈ ℂ ∙ v → g ∈ M.mt

variable {M : MHS n}

private lemma Line.add {a b} (ha : Line M a) (hb : Line M b) : Line M (a + b) := by
  obtain ⟨e, v, rv, nv, hv, cv⟩ := ha
  obtain ⟨f, w, rw, nw, hw, -⟩ := hb
  refine ⟨e.tens f, vecTensor v w, rv.vecTensor rw, vecTensor_ne_zero nv nw, ?_, ?_⟩
  · intro t
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor, hv, hw,
      vecTensor_smul_left, map_smul, smul_smul, ← hodgeChar_add]
    rfl
  · intro g h
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    rw [← map_smul] at hc
    exact cv g (mem_span_of_vecTensor_eq hc.symm (gl_mulVec_ne_zero _ nw))

private lemma Line.multiple {a b : ℤ} (ha : Line M a) (hb : 0 < b) : Line M (b * a) := by
  induction b, hb using Int.leInduction
  · simpa using ha
  · rename_i ih
    rw [add_mul, one_mul]
    exact ih.add ha

private lemma line_zero_of_both {a b : ℤ} (ha : Line M a) (hb : Line M b)
    (h : a ≤ 0) (h' : 0 ≤ b) : Line M 0 := by
  rcases h.eq_or_lt with rfl | h
  · exact ha
  rcases h'.eq_or_lt with rfl | h'
  · exact hb
  rw [show 0 = b * a + -a * b by rw [neg_mul, mul_comm b, add_neg_cancel]]
  exact (ha.multiple h').add (hb.multiple (neg_pos.mpr h))

private lemma Line.vector (h : Line M 0) : VectorChevalley M.mt := by
  obtain ⟨e, v, rv, nv, hv, cv⟩ := h
  refine ⟨e, v, rv, nv, fun g => ⟨?_, fun hg => cv g
    (by rw [hg]; exact Submodule.mem_span_singleton_self _)⟩⟩
  apply fixes_tensor_zSubgroupClosureOver e rv
  rintro _ ⟨t, rfl⟩
  rw [hv]
  simp [hodgeChar_apply]

private lemma positive_F (hF : M.F 1 = ⊥) {e : TensorExpr} (he : e.Positive)
    {p : ℤ} (hp : 0 < p) : (M.eval e).F p = ⊥ := by
  induction he generalizing p with
  | x => exact bot_unique ((M.opposed.antiF (show 1 ≤ p by omega)).trans hF.le)
  | one =>
    rw [MHS.eval_one, MHS.unit, MHS.step_F, stepF, ite_eq_right (by omega)]
  | plus _ _ ih jh => rw [MHS.eval_plus, MHS.sum_F, ih hp, jh hp]; simp [sumSub]
  | tens _ _ ih jh =>
    rw [MHS.eval_tens, MHS.tens_F]
    refine bot_unique (convSub_le fun i j hij => ?_)
    rcases show 0 < i ∨ 0 < j by omega with hi | hj
    · rw [ih hi]; simp
    · rw [jh hj]; simp

private lemma dual_comm (e : TensorExpr) (g : GL n ℂ) :
    e.eval (glDual g) = glDual (e.eval g) := by
  induction e with
  | x => rfl
  | one => exact (map_one _).symm
  | plus _ _ ih jh =>
    rw [TensorExpr.eval_plus, TensorExpr.eval_plus, glDual_glSum, ih, jh]
  | tens _ _ ih jh =>
    rw [TensorExpr.eval_tens, TensorExpr.eval_tens, glDual_glTens, ih, jh]
  | dual _ ih =>
    rw [TensorExpr.eval_dual, TensorExpr.eval_dual, ih]

private lemma line_exists (e : TensorExpr) {v : e.idx n → ℂ}
    (rv : IsRationalPoint ℚ v) (nv : v ≠ 0)
    (chev : ∀ g, g ∈ M.mt ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ a, Line M a ∧ (M.eval e).piece (a, a) ≠ ⊥ := by
  have real : star v = v := rv Complex.conjAe.toRingEquiv (.rat _)
  have stable t : ((M.eval e).action t).val *ᵥ v ∈ ℂ ∙ v := by
    rw [MHS.eval_action]
    exact (chev _).mp (M.action_mem_mt t)
  obtain ⟨a, ha⟩ := MHS.line_real real stable
  refine ⟨a, ⟨e, v, rv, nv, fun t => ?_, fun g => (chev g).mpr⟩, fun h => nv ?_⟩
  · rw [← MHS.eval_action]
    exact MHS.action_mulVec _ t ha
  · rwa [h] at ha

private lemma line_nonpos (hF : M.F 1 = ⊥) : ∃ a ≤ 0, Line M a := by
  obtain ⟨e, v, he, rv, nv, chev⟩ := chevalley_line ℚ M.mt M.zClosed_mt M.definedOver_mt
  obtain ⟨a, ha, ne⟩ := line_exists e rv nv chev
  refine ⟨a, ?_, ha⟩
  obtain ⟨_, ht⟩ := (M.eval e).opposed.topF
  have : a < 1 := ((M.eval e).opposed.piece_fst_mem ht (positive_F hF he zero_lt_one) ne).2
  omega

private lemma line_nonneg (hF : M.F 1 = ⊥) : ∃ b ≥ 0, Line M b := by
  obtain ⟨e, v, he, rv, nv, chev⟩ := chevalley_line ℚ (M.mt.comap glDual)
    (M.zClosed_mt.comap regular_glDual)
    (M.definedOver_mt.comap (equivariant_glDual ℚ))
  have chev' g : g ∈ M.mt ↔ (e.dual.eval g).val *ᵥ v ∈ ℂ ∙ v := by
    rw [TensorExpr.eval_dual, ← dual_comm, ← chev, Subgroup.mem_comap, glDual_glDual]
  obtain ⟨b, hb, ne⟩ := line_exists e.dual rv nv chev'
  refine ⟨b, ?_, hb⟩
  have ht : (M.eval e.dual).F 0 = ⊤ := by
    rw [MHS.eval_dual, MHS.dual_F, sub_zero, positive_F hF he zero_lt_one, dotPerp_bot]
  obtain ⟨_, hf⟩ := (M.eval e.dual).opposed.botF
  exact ((M.eval e.dual).opposed.piece_fst_mem ht hf ne).1

private lemma vector_chevalley (hF : M.F 1 = ⊥) : VectorChevalley M.mt := by
  obtain ⟨a, ha, la⟩ := line_nonpos hF
  obtain ⟨b, hb, lb⟩ := line_nonneg hF
  exact (line_zero_of_both la lb ha hb).vector

end

/-! ## Equations -/

section

variable {X : HSys n} {M : MHS n} (h : X.group = M.mt)

private lemma transport {e : TensorExpr} {g : GL n ℂ} (hg : g ∈ X.torsor) :
    e.eval g ∈ (X.eval e).torsor := by
  rw [torsor_eval]
  exact ⟨_, hg, rfl⟩

include h

private lemma subspace_iff (e : TensorExpr) (U) :
    (M.eval e).IsSub U ↔ (X.eval e).IsSub U := by
  rw [MHS.isSub_iff_mt, isSub_iff_group, MHS.mt_eval, group_eval, h]

private lemma hodge_iff (e : TensorExpr) (v) :
    (M.eval e).IsHodge v ↔ (X.eval e).IsInvariant v := by
  rw [MHS.isHodge_iff_mt, isInvariant_iff_group, MHS.mt_eval, group_eval, h]

private lemma relation (gen : X.Generic) (p) :
    p ∈ GLRelations qbar {X.P} ↔ SubspaceEquation X M p := by
  constructor
  · intro hp
    -- Linearize p(g) = w e(g) v and take U the orbit-span of v.
    obtain ⟨e, v₀, lin⟩ := exists_coeff_polys.{0, 0} n p.totalDegree
    obtain ⟨w₀, eq⟩ := lin qbar p le_rfl
    let v : e.idx n → ℂ := fun i => v₀ i
    let w : e.idx n → ℂ := algebraMap qbar ℂ ∘ w₀
    have rv : IsRationalPoint ℚ v := fun σ _ => funext fun _ => map_intCast σ _
    have rv' : DefinedOver ℚ ({v} : Set _) := by rintro σ hσ _ rfl; exact rv σ hσ
    have hU := (subspace_iff h _ _).mpr ((X.eval e).isSub_glOrbitSpan rv')
    refine ⟨e, _, v, w, hU, rv, mem_glOrbitSpan _ _ rfl, isRationalPoint_pi_iff.mpr
      (fun i => isRationalPoint_algebraMap (w₀ i)), ?_, eq ℂ⟩
    change (X.eval e).dRSub (glOrbitSpan _ _) ≤ LinearMap.ker (dotProductEquiv ℂ _ w)
    rw [dRSub_glOrbitSpan_le, torsor_eval, ← gen]
    rintro _ ⟨g, hg, rfl⟩ _ rfl
    have hzero := mem_zClosureOver_iff_GLRelations.mp hg p hp
    rw [eq] at hzero
    exact hzero
  · rintro ⟨e, U, v, w, -, -, hv, -, hw, eq⟩ _ rfl
    rw [eq]
    exact hw _ ⟨v, hv, rfl⟩

private lemma solutions (gen : X.Generic) (g : GL n ℂ) :
    g ∈ X.torsor ↔ ∀ e U, (M.eval e).IsSub U →
      U.map (e.eval g).val.mulVecLin = (X.eval e).dRSub U := by
  constructor
  · intro hg e U hU
    exact ((subspace_iff h e U).mp hU).glSub_eq (transport hg)
  · intro htrans
    rw [← gen, mem_zClosureOver_iff_GLRelations]
    intro p hp
    obtain ⟨e, U, v, w, hU, -, hv, -, hw, eq⟩ := (relation h gen p).mp hp
    rw [eq]
    apply hw
    rw [← htrans e U hU]
    exact ⟨v, hv, rfl⟩

private lemma equations [RealizationTheory] [TensorEquationTheorem]
    (gen : X.Generic) (hm : X.HasMHS id M) : Equations X M where
  subspace e U hU := ((subspace_iff h e U).mp hU).defined_dR
  tensor e v hv :=
    let hi := (hodge_iff h e v).mp hv
    ⟨hi.rat_dR, fun _ hg => hi.torsor_mulVec (transport hg)⟩
  tensor_polynomial e v hv :=
    let hi := (hodge_iff h e v).mp hv
    TensorEquationTheorem.exists_poly _ e _ _ (hi.rat.of_rat _) hi.rat_dR
  solutions := solutions h gen
  relation := relation h gen
  mt_subspaces g := by
    constructor
    · intro hg e U hU
      exact ((M.isSub_eval_iff e U).mp hU).2 g hg
    · intro hg
      rw [← h, ← X.P_mul_mem_torsor, solutions h gen]
      intro e U hU
      change glSub (e.eval _) _ = glSub (e.eval X.P) _
      rw [map_mul, glSub_mul, (hg e U hU).glSub_eq]
  mt_tensors hF g := by
    constructor
    · intro hg e v hv
      exact ((M.isHodge_eval_iff e v).mp hv).2 g hg
    · intro hg
      obtain ⟨e, v, hv, _, chev⟩ := vector_chevalley hF
      rw [chev]
      apply hg
      exact (M.isHodge_eval_iff e v).mpr ⟨hv, fun g => (chev g).mp⟩
  effective := by
    rintro ⟨_, f, hf⟩
    rw [← hm.F_eq, hf.F]
    rfl
  stronger hF := by
    have chev : VectorChevalley X.group := h.symm ▸ vector_chevalley hF
    rw [funext₂ fun e v => propext (hodge_iff h e v)]
    have sol := tensorSolutions_eq_torsor X chev
    refine ⟨sol, ?_⟩
    rw [TensorEquationTheorem.span, sol, ← gen, GLRelations_zClosureOver]
    · exact isInvariant_iff_group.mpr ⟨isRationalPoint_zero, fun _ _ => mulVec_zero _⟩
    · intro e v hv
      exact ⟨hv.rat.of_rat _, hv.rat_dR⟩

end

public theorem Theorem.assemblyStep (h : IndividualPeriods)
    [RealizationTheory] [TensorEquationTheorem] : Theorem where
  equations X hX M hm :=
    let c := h (.inl hX)
    OneEquations.equations (c.group.trans hm.mt_eq) c.generic hm
  poly e v w hv hw := by
    choose p hp using TensorEquationTheorem.exists_poly qbar e v 0
      (hv.of_rat _) isRationalPoint_zero
    choose c hc using fun i => isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp hw i)
    refine ⟨∑ i, MvPolynomial.C (c i) * p i, fun g => ?_⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, hc, hp, Pi.zero_apply, sub_zero]
    rfl

end OAI.NumberTheory.Transcendence.MixedTate.OneEquations
