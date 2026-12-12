module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.AbPeriods
public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generic
public import OAI.NumberTheory.Transcendence.Groups.Representation.CharacterRational
public import OAI.NumberTheory.Transcendence.Groups.MatrixFieldMore
import OAI.NumberTheory.Transcendence.Groups.RSys.Torsor

/-! # Comparison periods as points, character evaluations

We give the basic calculus of algebraic trivializations of period torsors,
and associate to every regular character its multiplicative class, well-defined
and compatible with restrictions. We also characterize these classes by their
σ-jumps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.EI

open Groups Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : HSys n} {Y : HSys m}

def jumpEl (X : HSys n) {σ : GalC} (hσ : Fixes σ qbar) : X.group :=
  ⟨X.jump σ, X.jump_mem_group hσ⟩

lemma jump_proj (h : X.GeneratedBy Y) {σ : GalC} (hσ : Fixes σ qbar) :
    h.proj (jumpEl Y hσ) = jumpEl X hσ :=
  h.proj_jump hσ

theorem isPeriodPoint_iff {p : X.group} :
    IsPeriodPoint X p ↔ ∀ σ : GalC, ∀ hσ : Fixes σ qbar,
      twist σ p.val = (p * jumpEl X hσ).val := by
  unfold IsPeriodPoint IsRationalPoint
  refine forall_congr' fun σ => forall_congr' fun hσ => ?_
  rw [twist_mul, twist_inv]
  change _ ↔ twist σ p.val = p.val * (X.P⁻¹ * twist σ X.P)
  rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, ← inv_mul_eq_iff_eq_mul]
  simp only [_root_.mul_inv_rev, inv_inv]
  exact eq_comm

theorem IsPeriodPoint.twist_eq {p : X.group} (hp : IsPeriodPoint X p)
    {σ : GalC} (hσ : Fixes σ qbar) : twist σ p.val = (p * jumpEl X hσ).val :=
  isPeriodPoint_iff.mp hp σ hσ

theorem IsPeriodPoint.proj {p : Y.group} (hp : IsPeriodPoint Y p) (h : X.GeneratedBy Y) :
    IsPeriodPoint X (h.proj p) := by
  apply isPeriodPoint_iff.mpr
  intro σ hσ
  rw [h.rationalOn_proj.twist_eq (Fixes.rat σ) (hp.twist_eq hσ), map_mul, jump_proj]

lemma periodPoint_exists (X : HSys n) : ∃ p, IsPeriodPoint X p := by
  obtain ⟨q, hq, h⟩ := X.exists_isRationalPoint_torsor
  refine ⟨⟨_, X.inv_mul_mem_group hq X.P_mem_torsor⟩, ?_⟩
  change IsRationalPoint qbar (X.P * (q⁻¹ * X.P)⁻¹)
  simpa

def perPoint (X : HSys n) : X.group := (periodPoint_exists X).choose

lemma perPoint_spec (X : HSys n) : IsPeriodPoint X (perPoint X) :=
  (periodPoint_exists X).choose_spec

lemma lift_rational (h : X.GeneratedBy Y) {x : X.group} (hx : IsRationalPoint qbar x.val) :
    ∃ y, IsRationalPoint qbar y.val ∧ h.proj y = x := by
  let s := {y | h.rep y = x.val}
  have hc := Y.zClosed_group.image_val (v := s) (h.regular_rep.zClosed_eq regular_const)
  have hd : DefinedOver qbar (Subtype.val '' s) := by
    rintro σ hσ _ ⟨y, hy, rfl⟩
    refine ⟨⟨_, Y.definedOver_group σ (Fixes.rat σ) y.prop⟩, ?_, rfl⟩
    simp only [s, Set.mem_ofPred_eq] at *
    rw [← h.rationalOn_rep σ (Fixes.rat σ), Subtype.coe_eta, hy, hx σ hσ]
    exact y.prop
  obtain ⟨u, hu⟩ := h.surjective_proj x
  obtain ⟨_, ⟨y, e, rfl⟩, hy⟩ := hc.exists_isRationalPoint hd
    ⟨_, u, congrArg Subtype.val hu, rfl⟩
  exact ⟨y, hy, Subtype.ext e⟩

lemma IsPeriodPoint.translate {p a : X.group} (hp : IsPeriodPoint X p)
    (ha : IsRationalPoint qbar a.val) : IsPeriodPoint X (a*p) := by
  apply isPeriodPoint_iff.mpr
  intro σ hσ
  rw [Subgroup.coe_mul, twist_mul, ha σ hσ, hp.twist_eq hσ, mul_assoc]
  rfl

lemma IsPeriodPoint.div {p p' : X.group} (hp : IsPeriodPoint X p) (hp' : IsPeriodPoint X p') :
    IsRationalPoint qbar (p/p').val := by
  intro σ hσ
  simp only [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv, twist_mul, twist_inv,
    hp.twist_eq hσ, hp'.twist_eq hσ]
  group

lemma IsPeriodPoint.exists_lift {p : X.group} (hp : IsPeriodPoint X p) (h : X.GeneratedBy Y) :
    ∃ q, IsPeriodPoint Y q ∧ h.proj q = p := by
  obtain ⟨q, hq⟩ := periodPoint_exists Y
  obtain ⟨a, ha, e⟩ := lift_rational h (hp.div (hq.proj h))
  exact ⟨_, hq.translate ha, by rw [map_mul, e, div_mul_cancel]⟩

lemma IsPeriodPoint.field {p : X.group} (hp : IsPeriodPoint X p) :
    matrixField qbar p.val = matrixField qbar X.P :=
  (IsRationalPoint.matrixField_eq hp).symm

lemma jump_surj_rat (h : X.Generic) {g : X.group} (hg : IsRationalPoint qbar g.val) :
    ∃ (σ : GalC) (hσ : Fixes σ qbar), jumpEl X hσ = g := by
  have hm : X.P * g.val ∈ zClosureOver qbar {X.P} := by
    rw [h]
    exact (X.P_mul_mem_torsor _).mpr g.prop
  have hf := matrixField_mul_le (K := qbar) (p := X.P * g.val) le_rfl
    (matrixField_le_iff_rational.mpr (hg.inv.mono _))
  rw [mul_inv_cancel_right] at hf
  obtain ⟨σ, hσ, e⟩ := zClosureOver_conjugate hm hf
  refine ⟨σ, hσ, Subtype.ext ?_⟩
  change X.P⁻¹ * twist σ X.P = _
  rw [e, inv_mul_cancel_left]

lemma char_rat {χ : X.group →* ℂˣ} (hr : Regular χ) : RationalOn qbar χ :=
  hr.rationalOn_character X.zClosed_group (X.definedOver_group.of_rat qbar)

lemma CharacterValue.mono (h : X.GeneratedBy Y) {z : ℂ} (hz : CharacterValue X z) :
    CharacterValue Y z := by
  obtain ⟨p, hp, χ, hr, _, rfl⟩ := hz
  obtain ⟨_, hq, rfl⟩ := hp.exists_lift h
  have reg : Regular (χ.comp h.proj) := hr.comp h.regular_proj
  exact ⟨_, hq, _, reg, char_rat reg, rfl⟩

lemma CharacterValue.mem {z : ℂ} (hz : CharacterValue X z) : z ∈ matrixField qbar X.P := by
  obtain ⟨p, hp, χ, _, hχ, rfl⟩ := hz
  rw [← hp.field]
  exact hχ.unit_mem_matrixField p

lemma CharacterValue.ne_zero {z : ℂ} (hz : CharacterValue X z) : z ≠ 0 := by
  obtain ⟨p, _, χ, _, _, rfl⟩ := hz
  exact Units.ne_zero _

def charClass (X : HSys n) (χ : X.group →* ℂˣ) : MClass :=
  mclass (χ (perPoint X))

variable {χ : X.group →* ℂˣ}

lemma IsPeriodPoint.charClass_eq {p : X.group} (hp : IsPeriodPoint X p) (hr : Regular χ) :
    charClass X χ = mclass (χ p) := by
  rw [charClass, mclass_eq_iff (Units.ne_zero _) (Units.ne_zero _)]
  have h := (char_rat hr).isRationalPoint ((perPoint_spec X).div hp)
  rw [map_div, isRationalPoint_units_iff, isRationalPoint_iff_mem, Units.val_div_eq_div_val] at h
  exact h

lemma charClass_proj (h : X.GeneratedBy Y) (hr : Regular χ) :
    charClass Y (χ.comp h.proj) = charClass X χ :=
  (((perPoint_spec Y).proj h).charClass_eq hr).symm

lemma mclass_eq_iff_jump {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    mclass z = mclass w ↔ ∀ σ : GalC, Fixes σ qbar → σ z / z = σ w / w := by
  rw [mclass_eq_iff hz hw, ← isRationalPoint_iff_mem]
  refine forall_congr' fun σ => forall_congr' fun _ => ?_

  change σ _ = _ ↔ _
  rw [map_div₀, div_eq_div_iff ((map_ne_zero σ).mpr hw) hw, div_eq_div_iff hz hw, mul_comm z]

lemma mclass_eq_charClass (hr : Regular χ) {z : ℂ} (hz : z ≠ 0) :
    mclass z = charClass X χ ↔
      ∀ σ : GalC, ∀ hσ : Fixes σ qbar, σ z / z = χ (jumpEl X hσ) := by
  rw [charClass, mclass_eq_iff_jump hz (Units.ne_zero _)]
  refine forall_congr' fun σ => forall_congr' fun hσ => ?_
  have e := (char_rat hr).twist_eq hσ ((perPoint_spec X).twist_eq hσ)
  rw [map_mul] at e
  change _ = (twist σ (χ (perPoint X))).val / _ ↔ _
  rw [e, Units.val_mul, mul_div_cancel_left₀ _ (Units.ne_zero _)]

lemma charClass_one (X : HSys n) : charClass X 1 = 0 := mclass_one

lemma charClass_mul (χ ψ : X.group →* ℂˣ) :
    charClass X (χ * ψ) = charClass X χ + charClass X ψ :=
  mclass_mul (Units.ne_zero _) (Units.ne_zero _)

lemma charClass_div (χ ψ : X.group →* ℂˣ) :
    charClass X (χ / ψ) = charClass X χ - charClass X ψ := by
  unfold charClass
  rw [MonoidHom.div_apply, Units.val_div_eq_div_val, mclass_div (Units.ne_zero _) (Units.ne_zero _)]

lemma charClass_pow (χ : X.group →* ℂˣ) (d : ℕ) :
    charClass X (χ ^ d) = d • charClass X χ :=
  mclass_pow ..

lemma charClass_zpow (χ : X.group →* ℂˣ) (d : ℤ) :
    charClass X (χ ^ d) = d • charClass X χ := by
  rw [charClass, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, mclass_zpow]
  rfl

lemma all_of_rat {H : Subgroup (GL n ℂ)} (hc : ZClosed (SetLike.coe H))
    (hd : DefinedOver qbar (SetLike.coe H)) {p : H → Prop}
    (hp : ZClosed {g | p g}) (h : ∀ g : H, IsRationalPoint qbar g.val → p g)
    (g : H) : p g := by
  have hm := zClosure_minimal
    (fun _ hx => show _ ∈ Subtype.val '' {g | p g} from ⟨⟨_, hx.1⟩, h _ hx.2, rfl⟩)
    (hc.image_val hp) ((hc.zClosure_isRationalPoint hd).ge g.prop)
  obtain ⟨y, hy, e⟩ := hm
  exact (Subtype.ext e : y = g) ▸ hy

lemma charClass_inj (h : X.Generic) {ψ : X.group →* ℂˣ} (hr : Regular χ) (hr' : Regular ψ)
    (e : charClass X χ = charClass X ψ) : χ = ψ := by
  apply MonoidHom.ext
  apply all_of_rat X.zClosed_group (X.definedOver_group.of_rat qbar) (hr.zClosed_eq hr')
  intro g hg
  obtain ⟨σ, hσ, rfl⟩ := jump_surj_rat h hg
  apply Units.ext
  exact ((mclass_eq_charClass hr (χ (perPoint X)).ne_zero).mp rfl σ hσ).symm.trans
    ((mclass_eq_charClass hr' (χ (perPoint X)).ne_zero).mp e σ hσ)

/-- Dedekind trick: a linear relation between character values is trivial if
the characters remain distinct upon restriction to a subgroup whose rational
points act through jumps fixing the coefficients. -/
lemma character_relation {H : Subgroup (GL n ℂ)} (hc : ZClosed (SetLike.coe H))
    (hd : DefinedOver qbar (SetLike.coe H)) (hle : H ≤ X.group)
    {ι : Type} [Fintype ι] (χ : ι → X.group →* ℂˣ) (hr : ∀ i, Regular (χ i))
    (hi : Function.Injective fun i => (χ i).comp (Subgroup.inclusion hle))
    (z a : ι → ℂ) (hz : ∀ i, z i ≠ 0) (hm : ∀ i, mclass (z i) = charClass X (χ i))
    (rel : ∑ i, a i * z i = 0)
    (fix : ∀ g : X.group, g.val ∈ H → IsRationalPoint qbar g.val →
      ∃ (σ : GalC) (hσ : Fixes σ qbar), jumpEl X hσ = g ∧ ∀ i, σ (a i) = a i) :
    ∀ i, a i = 0 := by
  let υ i := (χ i).comp (Subgroup.inclusion hle)
  let f := ∑ i, (a i * z i) • charFn (υ i)
  have hf : Regular f := by
    refine regular_iff.mpr (sum_mem fun i _ => (coords H).smul_mem ?_ _)
    have t : Regular (υ i) := (hr i).comp (regular_inclusion hle)
    exact t.charFn.mem_coords
  suffices f = 0 by
    intro i
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (linearIndependent_charFn.comp υ hi) (fun i => a i * z i) this i)).resolve_right (hz i)

  refine funext (all_of_rat hc hd (hf.zClosed_eq (regular_const (y := 0))) (fun g hg => ?_))
  obtain ⟨σ, hσ, e, ha⟩ := fix (Subgroup.inclusion hle g) g.prop hg
  have b := congrArg σ rel
  rw [map_sum, map_zero] at b
  rw [show f g = _ from Finset.sum_apply _ _ _]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) b
  change a i * z i * (χ i (Subgroup.inclusion hle g)) = _
  rw [map_mul, ha, ← e, mul_assoc]
  have j := (mclass_eq_charClass (hr i) (hz i)).mp (hm i) σ hσ
  rw [← j, mul_div_cancel₀ _ (hz i)]

end OAI.NumberTheory.Transcendence.Exponential.EI
