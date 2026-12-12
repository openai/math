module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.JointDifferentials
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley

import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.RSys.MTProj
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Eff.TensorDefs

/-! # Hodge tensor loci and generic Mumford–Tate groups

A rational tensor cuts out its fixing locus in a family of Hodge actions.
When a Tate summand is present, the Mumford–Tate group is the stabilizer of
a single rational tensor, so the group at a point outside every proper
Hodge locus is maximal in the family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Set
open scoped Kronecker

variable {n : Type} [DecidableEq n] [Fintype n]
variable {T : Type} {τ : T → HodgeAction n}

def tensorFixingLocus (τ : T → HodgeAction n) (e : TensorExpr) (v : e.idx n → ℂ) : Set T :=
  {t | ∀ z, (e.eval (τ t z)).val *ᵥ v = v}

lemma countable_hodgeLoci (τ : T → HodgeAction n) : (hodgeLoci τ).Countable := by
  have : Countable TensorExpr := TensorExpr.code_injective.countable
  unfold hodgeLoci
  simp_rw [ofPred_exists]
  exact countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _

lemma mem_hodgeLoci_iff {s : Set T} :
    s ∈ hodgeLoci τ ↔ ∃ e v, IsRationalPoint ℚ v ∧ s = tensorFixingLocus τ e v := by
  constructor
  · rintro ⟨e, v, rfl⟩
    exact ⟨e, _, isRationalPoint_vecMap v, rfl⟩
  · rintro ⟨e, v, h, rfl⟩
    obtain ⟨w, rfl⟩ := isRationalPoint_vec_iff.mp h
    exact ⟨e, w, rfl⟩

lemma mem_hodgeLocus_of_mumfordTateGroup_le {s : Set T} (h : s ∈ hodgeLoci τ) {t u : T}
    (ht : t ∈ s) (hle : mumfordTateGroupOfAction (τ u) ≤ mumfordTateGroupOfAction (τ t)) : u ∈ s := by
  obtain ⟨e, v, hv, rfl⟩ := mem_hodgeLoci_iff.mp h
  exact fun z => fixes_tensor_zSubgroupClosureOver e hv
    (by rintro _ ⟨a, rfl⟩; exact ht a) _
    (hle (subset_zSubgroupClosureOver ℚ _ (mem_range_self z)))

lemma avoidsProperHodgeLoci_of_mumfordTateGroup_eq_generic {t : T} (ht : mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ) : AvoidsProperHodgeLoci τ t :=
  fun _ h m u => mem_hodgeLocus_of_mumfordTateGroup_le h m (by rw [ht]; exact le_iSup (mumfordTateGroupOfAction <| τ ·) u)

lemma mumfordTateGroup_le_of_vectorStabilizer {t : T} (ht : AvoidsProperHodgeLoci τ t)
    (hc : RSys.VectorChevalley (mumfordTateGroupOfAction (τ t))) (u : T) :
    mumfordTateGroupOfAction (τ u) ≤ mumfordTateGroupOfAction (τ t) := by
  obtain ⟨e, v, hv, -, hf⟩ := hc
  have m : t ∈ tensorFixingLocus τ e v := fun z => (hf _).mp (subset_zSubgroupClosureOver ℚ _ (mem_range_self z))
  have h := ht _ (mem_hodgeLoci_iff.mpr ⟨_, _, hv, rfl⟩) m u
  intro g hg
  exact (hf g).mpr (fixes_tensor_zSubgroupClosureOver e hv
    (by rintro _ ⟨z, rfl⟩; exact h z) g hg)

lemma mumfordTateGroupOfAction_eq_rsys {L : IntermediateField ℚ ℂ} (X : RSys L HT n) :
    mumfordTateGroupOfAction X.T = X.mt id :=
  (X.mt_eq_zSubgroupClosureOver id).symm

/-- A mixed Hodge structure with Tate adjoined has a rational tensor stabilizer. -/
lemma vectorChevalley_withTateAction [Chevalley] {L : IntermediateField ℚ ℂ} {X : RSys L HT n}
    (h : (X.sum (archTate L)).IsMHS id) :
    RSys.VectorChevalley (mumfordTateGroupOfAction (withTateAction X.T)) := by
  change RSys.VectorChevalley (mumfordTateGroupOfAction (X.sum (archTate L)).T)
  rw [mumfordTateGroupOfAction_eq_rsys]
  apply RSys.vectorChevalley_mt (archTate_tateAction L)
  intro e v hv _ stable
  obtain ⟨a, ha⟩ := (h.eval e).T_line hv stable
  exact ⟨a, RSys.mem_hodgePiece.mp ha⟩

def systemOfActionFamily (τ : T → HodgeAction n) : RSys ⊤ (T × HT) n where
  P := 1
  T tz := τ tz.1 tz.2

def tateActionFamily (T : Type) : RSys ⊤ (T × HT) Unit :=
  systemOfActionFamily fun _ => (archTate ⊤).T

lemma mumfordTateGroup_le_of_withTateAction_le {t u : T} (h : mumfordTateGroupOfAction (withTateAction (τ t)) ≤ mumfordTateGroupOfAction (withTateAction (τ u))) :
    mumfordTateGroupOfAction (τ t) ≤ mumfordTateGroupOfAction (τ u) := by
  let X := systemOfActionFamily τ
  let Y := X.sum (tateActionFamily T)
  have ex (t : T) : X.mt (Prod.mk t) = mumfordTateGroupOfAction (τ t) := X.mt_eq_zSubgroupClosureOver _
  have ey (t : T) : Y.mt (Prod.mk t) = mumfordTateGroupOfAction (withTateAction (τ t)) := Y.mt_eq_zSubgroupClosureOver _
  have p : X.GeneratedBy Y := X.generatedBy_sum_left _
  rw [← ey, ← ey] at h
  rw [← ex, ← ex, ← p.map_mt, ← p.map_mt]
  exact Subgroup.map_mono (fun _ m => h m)

lemma mumfordTateGroup_eq_generic_of_isHodgeGeneric {t : T} (ht : IsHodgeGeneric τ t)
    (hc : RSys.VectorChevalley (mumfordTateGroupOfAction (withTateAction (τ t)))) :
    mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ :=
  le_antisymm (le_iSup (mumfordTateGroupOfAction <| τ ·) t)
    (iSup_le fun u => mumfordTateGroup_le_of_withTateAction_le (mumfordTateGroup_le_of_vectorStabilizer ht hc u))

section Retracts

variable {I m k l : Type} [DecidableEq m] [Fintype m]
variable [DecidableEq k] [Fintype k] [DecidableEq l] [Fintype l]

def IsSystemRetract (X : RSys ⊤ I n) (Y : RSys ⊤ I m) : Prop :=
  ∃ i p, X.IsHom Y i ∧ Y.IsHom X p ∧ p * i = 1

variable {X : RSys ⊤ I n} {Y : RSys ⊤ I m} {Z : RSys ⊤ I k} {W : RSys ⊤ I l}

lemma IsSystemRetract.id (X : RSys ⊤ I n) : IsSystemRetract X X :=
  ⟨_, _, X.isHom_id, X.isHom_id, one_mul _⟩

lemma IsSystemRetract.sum (a : IsSystemRetract X Y) (b : IsSystemRetract Z W) : IsSystemRetract (X.sum Z) (Y.sum W) := by
  obtain ⟨_, _, i, p, h⟩ := a
  obtain ⟨_, _, j, q, k⟩ := b
  exact ⟨_, _, i.sum j, p.sum q, by simp [fromBlocks_multiply, h, k]⟩

lemma IsSystemRetract.tens (a : IsSystemRetract X Y) (b : IsSystemRetract Z W) : IsSystemRetract (X.tens Z) (Y.tens W) := by
  obtain ⟨_, _, i, p, h⟩ := a
  obtain ⟨_, _, j, q, k⟩ := b
  exact ⟨_, _, i.tens j, p.tens q, by simp [← mul_kronecker_mul, h, k]⟩

lemma IsSystemRetract.dual (a : IsSystemRetract X Y) : IsSystemRetract X.dual Y.dual := by
  obtain ⟨_, _, i, p, h⟩ := a
  exact ⟨_, _, p.dual, i.dual, by simp [← transpose_mul, h]⟩

lemma IsSystemRetract.eval {f : TensorExpr} (a : IsSystemRetract X (Y.eval f)) (e : TensorExpr) :
    ∃ g, IsSystemRetract (X.eval e) (Y.eval g) := by
  induction e with
  | x => exact ⟨f, a⟩
  | one => exact ⟨.one, .id _⟩
  | plus _ _ l r =>
    obtain ⟨g, b⟩ := l
    obtain ⟨g', c⟩ := r
    exact ⟨g.plus g', b.sum c⟩
  | tens _ _ l r =>
    obtain ⟨g, b⟩ := l
    obtain ⟨g', c⟩ := r
    exact ⟨g.tens g', b.tens c⟩
  | dual _ l =>
    obtain ⟨g, b⟩ := l
    exact ⟨g.dual, b.dual⟩

lemma IsSystemRetract.exists_equivalent_fixedVector (a : IsSystemRetract X Y) {v : n → ℂ} (h : IsRationalPoint ℚ v) :
    ∃ w, IsRationalPoint ℚ w ∧
      ∀ z, ((X.T z).val *ᵥ v = v ↔ (Y.T z).val *ᵥ w = w) := by
  obtain ⟨i, p, hi, -, e⟩ := a
  refine ⟨_, hi.rat.mulVec h, fun z => ?_⟩
  rw [mulVec_mulVec, ← hi.comm, ← mulVec_mulVec]
  have : Function.LeftInverse p.mulVec i.mulVec := fun x =>
    by rw [mulVec_mulVec, e, one_mulVec]
  exact this.injective.eq_iff.symm

end Retracts

lemma HasTateSummand.hodgeLoci_withTateAction_subset (h : HasTateSummand τ) : hodgeLoci (withTateAction ∘ τ) ⊆ hodgeLoci τ := by
  let X := systemOfActionFamily τ
  have ht : IsSystemRetract (tateActionFamily T) X := by
    obtain ⟨i, p, hi, hp, b, s⟩ := h
    exact ⟨i, p, ⟨hi, isRationalPoint_top _, fun z => (s z.1 z.2).1⟩,
      ⟨hp, isRationalPoint_top _, fun z => (s z.1 z.2).2⟩, b⟩
  have a : IsSystemRetract (X.sum (tateActionFamily T)) (X.eval (.plus .x .x)) := (IsSystemRetract.id X).sum ht
  intro _ l
  obtain ⟨e, v, hv, rfl⟩ := mem_hodgeLoci_iff.mp l
  obtain ⟨f, p⟩ := a.eval e
  obtain ⟨w, hw, r⟩ := p.exists_equivalent_fixedVector hv
  exact mem_hodgeLoci_iff.mpr ⟨f, w, hw, Set.ext fun t => forall_congr' (fun z => r (t, z))⟩

/-! ## Tensor stabilizers from a Tate summand -/

theorem tateSummand_stabilizer_and_genericMumfordTateGroup [Chevalley]
    {M : MHS n}
    (tate : HasTateSummand (fun _ : Unit => (M.action : HodgeAction n))) :
    (∃ (e : TensorExpr) (v : e.idx n → ℂ), IsRationalPoint ℚ v ∧ v ≠ 0 ∧
      ∀ g, g ∈ mumfordTateGroupOfAction M.action ↔ (e.eval g).val *ᵥ v = v) ∧
    ∀ {T : Type} {τ : T → HodgeAction n} {t}, τ t = M.action → AvoidsProperHodgeLoci τ t →
      mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ := by
  let X : RSys ⊤ HT n := ⟨1, M.action⟩
  let Y := X.sum (archTate ⊤)
  have ht : IsSystemRetract (archTate ⊤) X := by
    obtain ⟨i, p, hi, hp, b, s⟩ := tate
    exact ⟨i, p, ⟨hi, isRationalPoint_top _, fun z => (s () z).1⟩,
      ⟨hp, isRationalPoint_top _, fun z => (s () z).2⟩, b⟩
  have part : IsSystemRetract Y (X.eval (.plus .x .x)) := (IsSystemRetract.id X).sum ht
  suffices r : RSys.VectorChevalley (mumfordTateGroupOfAction M.action) from
    ⟨r, fun {_ τ t} eq h => le_antisymm (le_iSup (mumfordTateGroupOfAction <| τ ·) t)
      (iSup_le (mumfordTateGroup_le_of_vectorStabilizer h (by rwa [eq])))⟩
  obtain ⟨e, v, vr, vn, hv⟩ := Chevalley.line ℚ _
    (zClosed_zSubgroupClosureOver ℚ (range M.action))
    (definedOver_zSubgroupClosureOver ℚ _)
  -- A rational stable line has Hodge type (a, a).
  have real : star v = v := vr Complex.conjAe.toRingEquiv (.rat _)
  have stable t : ((M.eval e).action t).val *ᵥ v ∈ ℂ ∙ v := by
    rw [MHS.eval_action]
    exact (hv _).mp (subset_zSubgroupClosureOver ℚ _ (mem_range_self t))
  obtain ⟨a, ha⟩ := MHS.line_real real stable
  have ha' t : (e.eval (M.action t)).val *ᵥ v = hodgeChar (a,a) t • v := by
    rw [← MHS.eval_action]; exact MHS.action_mulVec _ t ha
  obtain ⟨f, w, wr, wn, hw⟩ := exists_tensor_linePow n a
  obtain ⟨b, i, p, hi, -, hip⟩ := part.eval f
  have hb t : (b.eval (M.action t)).val *ᵥ (i *ᵥ w) =
      (gl1 ((archTate ⊤).T t)^a).val • (i *ᵥ w) := by
    change ((X.eval b).T t).val *ᵥ _ = _
    rw [mulVec_mulVec, ← hi.comm, ← mulVec_mulVec]
    change i *ᵥ (f.eval (glSum _)).val *ᵥ w = _
    rw [hw, mulVec_smul]
  have hr := vr.vecTensor (hi.rat.mulVec wr)
  have hn : i *ᵥ w ≠ 0 := fun h => wn (by simpa [mulVec_mulVec, hip] using congrArg (p *ᵥ ·) h)
  refine ⟨e.tens b, _, hr, vecTensor_ne_zero vn hn, fun g => ⟨?_, ?_⟩⟩
  · apply fixes_tensor_zSubgroupClosureOver _ hr
    rintro _ ⟨t, rfl⟩
    have tat : gl1 ((archTate ⊤).T t) = _ := archTate_tateAction _ t
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor, ha', hb, vecTensor_smul_left,
      map_smul, tat, hodgeChar_apply, ← mul_zpow, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, Units.val_mul, _root_.inv_zpow]
    exact smul_inv_smul₀ (zpow_ne_zero _ (mul_ne_zero t.1.ne_zero t.2.ne_zero)) _
  · intro hg
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at hg
    exact (hv g).mpr (mem_span_of_vecTensor_eq hg (gl_mulVec_ne_zero _ hn))

end OAI.NumberTheory.Transcendence.IteratedPeriods
