module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.StructureDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Grade
public import OAI.NumberTheory.Transcendence.Groups.RSys.Goursat
import OAI.NumberTheory.Transcendence.Groups.Group.Commutator

/-!
# Level filtration

* Lower central series of the unipotent radical on systems.
* Tensor closure of level subcategories.
* Quotient by `gamma` represents intersection with level.
* In weighted categories: level zero is semipure; higher levels
  exhaust (by strict lowering of weights).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

theorem ZClosed.zConnected_radical [StructureTheory] {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (G : Set (GL n ℂ))) :
    ZConnected (SetLike.coe (unipotentRadical G)) := by
  rw [zConnected_iff_le_zIdentityComponent]
  intro g hg
  exact hG.theory.radical_closed.theory.mem_component hg (hG.theory.radical_unipotent hg)

namespace RSys

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u} {p : Pred K I}
variable {X : RSys K I n} {Y : RSys K I m} {c : ℕ}
variable {h : HT → I}

lemma Pred.level_iff : p.level c X ↔ p X ∧ X.gamma c = ⊥ := .rfl

lemma Pred.level_le (p : Pred K I) (c : ℕ) : p.level c ≤ p :=
  fun _ _ _ _ hX => hX.1

section

variable (X)

lemma gamma_zero : X.gamma 0 = X.radical := rfl

lemma antitone_gamma : Antitone X.gamma :=
  X.radical.lowerCentralSeries_antitone

lemma map_subtype_gamma (c : ℕ) :
    (X.gamma c).map X.group.subtype = (unipotentRadical X.group).lowerCentralSeries c := by
  rw [gamma, Subgroup.map_lowerCentralSeries, map_subtype_radical]

variable [StructureTheory]

lemma radical_normal : X.radical.Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (unipotentRadical_le _)).mpr
    X.zClosed_group.theory.radical_normal

lemma gamma_normal (c : ℕ) : (X.gamma c).Normal := by
  unfold gamma
  have := X.radical_normal
  infer_instance

lemma gamma_closed (c : ℕ) :
    ZClosed (SetLike.coe (X.gamma c)) := by
  have h := X.zClosed_group.theory.radical_closed.lowerCentralSeries
    X.zClosed_group.zConnected_radical c
  rw [← map_subtype_gamma] at h
  rw [← Subgroup.comap_map_eq_self_of_injective X.group.subtype_injective (X.gamma c)]
  exact h.preimage regular_subtype_val

lemma exists_level_quotient [Chevalley] (c : ℕ) :
    ∃ (a : FI) (Y : RSys K I a) (hy : Y.GeneratedBy X), hy.proj.ker = X.gamma c := by
  have := X.gamma_normal c
  apply X.exists_quotient _ (X.gamma_closed c)
  rw [map_subtype_gamma]
  exact (X.zClosed_group.theory.radical_definedOver X.definedOver_group).lowerCentralSeries c

end

lemma Pred.monotone_level (p : Pred K I) : Monotone p.level :=
  fun _ _ hle _ _ _ X hX => ⟨hX.1, eq_bot_iff.mpr ((X.antitone_gamma hle).trans hX.2.le)⟩

/-! ## Tensor closure -/

section

variable [StructureTheory]

lemma GeneratedBy.map_gamma (hy : Y.GeneratedBy X) (c : ℕ) :
    (X.gamma c).map hy.proj = Y.gamma c := by
  rw [gamma, gamma, Subgroup.map_lowerCentralSeries, hy.map_radical]

lemma GeneratedBy.gamma_bot_iff (hy : Y.GeneratedBy X) :
    Y.gamma c = ⊥ ↔ X.gamma c ≤ hy.proj.ker := by
  rw [← hy.map_gamma, Subgroup.map_eq_bot_iff]

lemma GeneratedBy.gamma_bot (hy : Y.GeneratedBy X) (hx : X.gamma c = ⊥) :
    Y.gamma c = ⊥ :=
  hy.gamma_bot_iff.mpr (hx.trans_le bot_le)

lemma gamma_sum_bot (hx : X.gamma c = ⊥) (hy : Y.gamma c = ⊥) :
    (X.sum Y).gamma c = ⊥ := by
  have hxl := X.generatedBy_sum_left Y
  have hyr := X.generatedBy_sum_right Y
  rw [(hxl.sum hyr).gamma_bot_iff, hxl.ker_proj_sum hyr]
  exact le_inf (hxl.gamma_bot_iff.mp hx) (hyr.gamma_bot_iff.mp hy)

lemma Pred.TensorClosed.level (hp : p.TensorClosed) (c : ℕ) : TensorClosed (p.level c) where
  unit := ⟨hp.unit, Subgroup.eq_bot_iff_forall _ |>.mpr
    (fun g _ => Subtype.ext ((group_unit K I).le g.prop))⟩
  sum _ _ _ _ _ _ _ _ hx hy := ⟨hp.sum hx.1 hy.1, gamma_sum_bot hx.2 hy.2⟩
  tens _ _ _ _ _ _ X Y hx hy := ⟨hp.tens hx.1 hy.1,
    ((X.generatedBy_sum_left Y).tens (X.generatedBy_sum_right Y)).gamma_bot
      (gamma_sum_bot hx.2 hy.2)⟩
  dual _ _ _ _ hx := ⟨hp.dual hx.1, (GeneratedBy.refl _).dual.gamma_bot hx.2⟩
  subquotient _ _ _ _ _ _ _ _ hx hs :=
    ⟨hp.subquotient hx.1 hs, hs.generatedBy.gamma_bot hx.2⟩

lemma Pred.TensorClosed.inf_level (hp : p.TensorClosed) (hX : p X) (hy : Y.GeneratedBy X)
    (hk : hy.proj.ker = X.gamma c) :
    X.Principal ⊓ p.level c = Y.Principal := by
  apply le_antisymm
  · rintro _ _ _ _ ⟨hz, _, hb⟩
    exact (GeneratedBy.generatedBy_iff_ker hz hy).mpr
      (hk.le.trans ((GeneratedBy.gamma_bot_iff hz).mp hb))
  · exact le_inf hy.principal_le ((hp.level c).principal_le
      ⟨hp.generatedBy hX hy, hy.gamma_bot_iff.mpr hk.ge⟩)

lemma Pred.Weighted.level_zero (hp : p.Weighted h) :
    p.level 0 = p.purePart h := by
  apply le_antisymm <;> intro _ _ _ _ hX
  · exact ⟨hX.1, (hp.radical_bot_iff hX.1).mp hX.2⟩
  · exact ⟨hX.1, (hp.radical_bot_iff hX.1).mpr hX.2⟩

end

/-! ## Exhaustiveness in weighted categories -/

namespace Lowers

variable {A B : Matrix n n ℂ} {d e : ℤ}

lemma sub (ha : X.Lowers h d A) (hb : X.Lowers h d B) : X.Lowers h d (A - B) := by
  intro w v hv
  rw [sub_mulVec]
  exact Submodule.sub_mem _ (ha w v hv) (hb w v hv)

lemma mul_group (ha : X.Lowers h d A) (hx : X.Weights h) (g : X.group) :
    X.Lowers h d (A * g.val.val) := by
  simpa only [add_zero] using ha.mul (hx.lowers_zero g)

lemma div (hx : X.Weights h) {a b : X.group} (hab : X.Lowers h d (a.val.val - b.val.val)) :
    X.Lowers h d ((a * b⁻¹).val.val - 1) := by
  have hp := hab.mul_group hx b⁻¹
  rw [Subgroup.coe_inv, sub_mul, Units.mul_inv] at hp
  exact hp

open scoped commutatorElement

lemma comm (hx : X.Weights h) {a b : X.group} (ha : X.Lowers h d (a.val.val - 1))
    (hb : X.Lowers h e (b.val.val - 1)) : X.Lowers h (d + e) (⁅a, b⁆.val.val - 1) := by
  rw [commutatorElement_def, mul_assoc (a * b), ← _root_.mul_inv_rev]
  apply div hx
  have hba := hb.mul ha
  rw [add_comm e] at hba
  have hab := (ha.mul hb).sub hba
  convert hab using 1
  simp only [Subgroup.coe_mul, Units.val_mul, mul_sub, sub_mul, mul_one, one_mul]
  abel

lemma lowerCentralSeries (hx : X.Weights h) {U : Subgroup X.group}
    (hu : ∀ g ∈ U, X.Lowers h 1 (g.val.val - 1)) (c : ℕ) :
    ∀ g ∈ U.lowerCentralSeries c, X.Lowers h (c + 1) (g.val.val - 1) := by
  induction c with
  | zero => simpa using hu
  | succ c ih =>
    rw [Nat.cast_succ, Subgroup.lowerCentralSeries_succ]
    change ⁅_, _⁆ ≤ Subgroup.ofDiv {g : X.group | X.Lowers h (c + 1 + 1) (g.val.val - 1)}
      ⟨1, fun _ _ _ => by simp⟩ (fun a ha b hb => div hx (by simpa using sub ha hb))
    rw [Subgroup.commutator_le]
    exact fun a ha b hb => comm hx (ih a ha) (hu b hb)

end Lowers

variable [StructureTheory]

lemma Pred.Weighted.exists_gamma_bot (hp : p.Weighted h) (hX : p X) :
    ∃ c, X.gamma c = ⊥ := by
  obtain ⟨c, hc⟩ := (hp.weights hX).exhausts.zeros
  refine ⟨c, (Subgroup.eq_bot_iff_forall _).mpr fun g hg => Subtype.ext (Units.ext ?_)⟩
  exact sub_eq_zero.mp (hc (le_add_of_nonneg_right zero_le_one)
    (Lowers.lowerCentralSeries (hp.weights hX).weights
      (fun _ => hp.lowers_radical hX) c g hg))

lemma Pred.Weighted.iSup_level (hp : p.Weighted h) : (⨆ c, p.level c) = p := by
  refine le_antisymm (iSup_le p.level_le) ?_
  intro _ _ _ _ hX
  obtain ⟨c, hc⟩ := hp.exists_gamma_bot hX
  exact (Pred.iSup_iff _ _).mpr ⟨c, hX, hc⟩

end RSys
end OAI.NumberTheory.Transcendence.Groups
