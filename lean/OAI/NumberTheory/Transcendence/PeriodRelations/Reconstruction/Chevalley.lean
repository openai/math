module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Invariants
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Reduction
public import OAI.NumberTheory.Transcendence.Groups.Hodge.System
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundSystem
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient

/-!
# Uniform Chevalley tester

For the system augmented by Tate, find a **single** tensor expression
such that the MT group is the stabilizer of some fixed vector there.
The expression itself comes as static output.

Combines:
* old uniform group degree bound (DegreeBound, RoundSystem);
* old moment and Chevalley machinery (Groups.Moment,
  Groups.Chevalley, LineChevalley);
* Hodge bounds API for basic systems.

Here the idea is we can test all possibilities in a format-controlled
menu, even in one shot (direct sum).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open Matrix Groups MumfordTate Polytime Marked

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- The Tate system. -/
def tate (K : IntermediateField ℚ ℂ) : Sys K Unit := tateSys.base bot_le

/-- Augment by Tate. -/
def aug (Y : Sys K n) := Y.sum (tate K)

namespace Test

/-- Line (s = all) or vector (s = {1}) criterion for membership in G. -/
def Tester (s : Set ℂ) (G : Subgroup (GL n ℂ)) (e : TensorExpr) : Prop :=
  ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
    ∀ g, g ∈ G ↔ ∃ c ∈ s, c • v = (e.eval g).val *ᵥ v

abbrev Line (G : Subgroup (GL n ℂ)) := Tester Set.univ G

abbrev Vector (G : Subgroup (GL n ℂ)) := Tester {1} G

section

variable {s : Set ℂ} {G : Subgroup (GL n ℂ)} {e f : TensorExpr}

lemma line_iff : Line G e ↔
    ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v := by
  simp [Line, Tester, Submodule.mem_span_singleton]

lemma vector_iff : Vector G e ↔
    ∃ v : e.idx n → ℂ, IsRationalPoint ℚ v ∧ v ≠ 0 ∧
      ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v = v := by
  unfold Vector Tester
  refine exists_congr fun v => and_congr Iff.rfl <| and_congr Iff.rfl <|
    forall_congr' fun g => iff_congr Iff.rfl ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, one_smul]
  exact eq_comm

lemma either (h : Tester s G e ∨ Tester s G f) : Tester s G (e.plus f) := by
  rcases h with ⟨v,hv,hn,h⟩ | ⟨w,hw,hn,h⟩
  · refine ⟨Sum.elim v 0, ?_, fun h0 => hn (funext fun i => congrFun h0 (.inl i)), fun g => ?_⟩
    · intro σ hσ
      ext (i|j)
      · exact congrFun (hv σ hσ) i
      · exact map_zero σ
    · rw [TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
        mulVec_zero, h]
      simp [funext_iff, TensorExpr.idx]
  · refine ⟨Sum.elim 0 w, ?_, fun h0 => hn (funext fun i => congrFun h0 (.inr i)), fun g => ?_⟩
    · intro σ hσ
      ext (i|j)
      · exact map_zero σ
      · exact congrFun (hw σ hσ) j
    · rw [TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
        mulVec_zero, h]
      simp [funext_iff, TensorExpr.idx]

/-- Direct sum. -/
def combine (l : List TensorExpr) := l.foldr TensorExpr.plus TensorExpr.one

lemma combine_spec {l : List TensorExpr} (he : e ∈ l) (h : Tester s G e) :
    Tester s G (combine l) := by
  induction l with
  | nil => simp at he
  | cons f l ih =>
    apply either
    rcases List.mem_cons.mp he with rfl|he
    · exact Or.inl h
    · exact Or.inr (ih he)

end

open TPower

/-- Uniform-expression Plücker line. Compare `chevalley_line`. -/
lemma wedge (n : Type) [DecidableEq n] [Fintype n] (e : TensorExpr) :
    ∃ f, ∀ (G : Subgroup (GL n ℂ)) (S : Submodule ℂ (e.idx n → ℂ)),
      DefinedOver ℚ (SetLike.coe S) →
      (∀ g, g ∈ G ↔ MatStable (e.eval g).val S) → Line G f := by
  choose f i _ hi using e.exists_power n
  refine ⟨combine ((List.range (Fintype.card (e.idx n) + 1)).map f), fun G S hS hG => ?_⟩
  let r := Module.finrank ℂ S
  have hr : r ≤ Fintype.card (e.idx n) := by simpa using S.finrank_le
  apply combine_spec (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨v, hv, hn, hw⟩ := hS.plucker_tensor r rfl
  refine line_iff.mpr ⟨v ∘ i r, fun σ hσ => congrArg (· ∘ i r) (hv σ hσ),
    fun h => hn ((i r).surjective.injective_comp_right h), fun g => ?_⟩
  rw [hG, hw, hi, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => (i r).surjective.injective_comp_right.eq_iff.symm)

/-- Group is cut out by rational equations through degree d. -/
def Cut (G : Subgroup (GL n ℂ)) (d : ℕ) : Prop :=
  ∀ g, (∀ p ∈ GLRelations ℚ G, p.totalDegree ≤ d →
    MvPolynomial.aeval (glEntries g) p = 0) → g ∈ G

/-- Uniform-expression line tester given bounded-degree equations.
Compare `chevalley_subspace`. -/
lemma line_cut (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ f, ∀ G : Subgroup (GL n ℂ), DefinedOver ℚ (SetLike.coe G) →
      Cut G d → Line G f := by
  obtain ⟨e,u,h⟩ := exists_coeff_polys.{0,0} n d
  obtain ⟨f,hf⟩ := wedge n e
  refine ⟨f, fun G hG hc => ?_⟩
  let H := G.map e.eval
  let x : e.idx n → ℂ := fun i => u i
  have hH : DefinedOver ℚ (SetLike.coe H) :=
    hG.image (fun σ _ => e.twist_eval σ)
  have hx : DefinedOver ℚ {x} :=
    definedOver_singleton_iff.mpr fun σ _ => funext fun _ => map_intCast σ _
  apply hf G (glOrbitSpan H {x}) (hH.glOrbitSpan hx)
  refine fun g => ⟨fun hg => matStable_glOrbitSpan H _ ⟨_, hg, rfl⟩, fun stable =>
    hc _ (fun p hp hd => ?_)⟩
  obtain ⟨v, hv⟩ := h ℚ p hd
  rw [hv ℂ]
  refine eq_of_mem_glOrbitSpan H _ (stable (mem_glOrbitSpan _ _ rfl))
    (f := dotProductEquiv ℂ _ _) (g := 0) ?_
  rintro _ ⟨y, hy, rfl⟩ _ rfl
  exact (hv ℂ y).symm.trans (mem_GLRelations.mp hp y hy)

end Test

/-- Actual Hodge cocharacter in weighted basis coordinates, bounded. -/
lemma mu_weights {Y : Sys K n} {d : ℕ}
    (h : Y.IsMHS RI.hod) (hd : FlagBounds Y d) :
    ∃ w b, Y.IsMuBasis RI.hod w b ∧ ∀ i, (w i).natAbs ≤ d := by
  obtain ⟨w,b,hw⟩ := h.exhausts.exists_basis
  exact ⟨w, b, hw, Round.natAbs_le_of_bounds hw h.exhausts
    ⟨hd.F_top le_rfl, hd.F_bot (by omega)⟩⟩

namespace Test

/-- Cut for M by applying the group degree bound over E killing components.
Compare RoundSystem. -/
lemma cut [RatGenMHS] {Y : Sys K n} {d : ℕ} (hd : FlagBounds Y d)
    {E : IntermediateField ℚ ℂ} [NumberField E] (he : K ≤ E)
    (he' : (Y.base he).group = Y.mt RI.hod)
    (h : (Y.base he).ComparisonResults) (ha : IsAdic (Y.base he)) :
    Cut (Y.mt RI.hod) (A3.degreeBound (Fintype.card n) d) := by
  rw [← he']
  let X := Y.base he
  obtain ⟨w,b,hw,hb⟩ := mu_weights (d := d) h.mhs
    ⟨hd.indices,@hd.W_bot,@hd.W_top,@hd.F_bot,@hd.F_top⟩
  have hg : zIdentityComponent X.group =
      zSubgroupClosureOver ℚ (Set.range (weightedBasisHom w b)) := by
    obtain ⟨M,hM⟩ := h.mhs
    have eq : M.mu = weightedBasisHom w b :=
      MonoidHom.ext (fun t => (hM.act _).symm.trans (hw t))
    rw [← h.mt_eq, hM.mt_eq, RatGenMHS.eq, eq]
  have dense : TwoDense X.group := by
    refine ⟨Arith.Local.stdEmbInt 2, 1, Set.range (X.rho Four.two),
      h.components.monodromy_closure Four.two, ?_⟩
    rintro _ ⟨g,rfl⟩
    refine ⟨GeneralLinearGroup.map (ZHat.proj Four.two) (adicHom X g), ?_⟩
    rw [← ha.adicHom_std, one_mul, inv_one, mul_one]
    rfl
  exact fun g => (A3.mem_iff_degreeBound dense hb hg X.definedOver_group g).mpr

/-- Static line expression from flag bound. -/
def first (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) : TensorExpr :=
  (line_cut n (A3.degreeBound (Fintype.card n) d)).choose

lemma first_good [RatGenMHS] {Y : Sys K n} {d : ℕ} (hd : FlagBounds Y d)
    {E : IntermediateField ℚ ℂ} [NumberField E] (he : K ≤ E)
    (he' : (Y.base he).group = Y.mt RI.hod)
    (h : (Y.base he).ComparisonResults) (ha : IsAdic (Y.base he)) :
    Line (Y.mt RI.hod) (first n d) :=
  (line_cut n _).choose_spec _ (Y.definedOver_mt _) (cut hd he he' h ha)

/-- Vector expression from line expression and a second flag bound. -/
def next (n : Type) [DecidableEq n] [Fintype n] (e : TensorExpr) (d : ℕ) : TensorExpr :=
  combine ((Finset.Icc (-(d:ℤ)) d).toList.map fun a =>
    e.tens (exists_tensor_linePow n a).choose)

lemma next_good {Y : Sys K n} {e : TensorExpr} {d : ℕ}
    (he : Line ((aug Y).mt RI.hod) e)
    (hm : ((aug Y).eval e).IsMHS RI.hod)
    (ht : (tate K).TateAction RI.hod)
    (hd : FlagBounds ((aug Y).eval e) d) :
    Vector ((aug Y).mt RI.hod) (next n e d) := by
  obtain ⟨v,vr,vn,hv⟩ := line_iff.mp he
  obtain ⟨a, ha⟩ := hm.T_line vr fun z =>
    (hv _).mp ((aug Y).T_mem_mt _ z)
  have hb := (hd.indices (a,a) (fun hz => vn (by rwa [hz, Submodule.mem_bot] at ha))).1
  apply combine_spec (List.mem_map.mpr
    ⟨a, Finset.mem_toList.mpr (Finset.mem_Icc.mpr (abs_le.mp hb)), rfl⟩)
  obtain ⟨w,wr,wn,hw⟩ := (exists_tensor_linePow n a).choose_spec
  have hr := vr.vecTensor wr
  refine vector_iff.mpr ⟨_, hr, vecTensor_ne_zero vn wn, fun g => ⟨?_, ?_⟩⟩
  · rw [RSys.mt_eq_zSubgroupClosureOver]
    refine fixes_tensor_zSubgroupClosureOver _ hr ?_ g
    rintro _ ⟨z,rfl⟩
    have hz := RSys.mem_hodgePiece.mp ha z
    rw [RSys.eval_T, aug, RSys.sum_T, hodgeChar_apply, ← mul_zpow] at hz
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor, aug]
    dsimp only
    rw [RSys.sum_T,
      hz, hw, ht, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mul,
      _root_.inv_zpow, map_smul, vecTensor_smul_left]
    exact inv_smul_smul₀ (zpow_ne_zero _ (mul_ne_zero z.1.ne_zero z.2.ne_zero)) _
  · intro hg
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at hg
    exact (hv g).mpr (mem_span_of_vecTensor_eq hg (gl_mulVec_ne_zero _ wn))

end Test

class TesterPT : Prop where
  tester : CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
    Basic Y ⟶ₚ
    SOMEP e, Ensure (Test.Vector ((aug Y).mt RI.hod) e) (Static e))

open AlgebraicNumbers

lemma augPT [PTCore] :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ Basic (aug Y)) := by
  pt_intro K _ n _ _ Y _
  pt_auto pt_have := PTCore.access K n Y
  unfold aug tate
  pt

theorem TesterPT.of_hypotheses (G : MumfordTate.G.TheoremG) [RatGenMHS]
    [Marked.Core] [PTCore] [PTFlags] [Early] :
    TesterPT := by
  constructor
  pt_intro K _ n _ _ Y _
  pt_auto pt_have := PTCore.access K n Y
  pt_auto pt_have := augPT K n Y
  pt_auto pt_obtain d hd := PTFlags.bounds K _ (aug Y)
  pt_auto pt_obtain E he := Early.shrink K _ (aug Y)
  let := he.1
  pt_auto pt_have hb := PTCore.base K E he.2.1 _ (aug Y)
  have hl := Test.first_good hd he.2.1 (he.2.2.2 _)
    (comparison G hb.proof) (adic G hb.proof)
  pt_have : Static (Test.first (n ⊕ Unit) d)
  · pt!
  pt_auto pt_have hw := PTCore.expr K _ (aug Y) (Test.first (n ⊕ Unit) d)
  pt_auto pt_obtain d₂ hd₂ := PTFlags.bounds K _
    ((aug Y).eval (Test.first (n ⊕ Unit) d))
  pt_use Test.next n (Test.first (n ⊕ Unit) d) d₂
  pt_split
  · pt!
  · exact Test.next_good hl (comparison G hw.proof).mhs G.comparison.tateAction hd₂

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
