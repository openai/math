module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Normalization
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Lift
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.GradedLaw.Graded
public import OAI.NumberTheory.Langlands.Twisted
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.FixedCharacter
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Joint character estimate (Z:joint)

For nontrivial simple characters, bring the lift back through inverse
comparison. By construction it is simple geometric of the expected weight,
and gives the character on the nose after normalization. If a Tate line
occurs, the character is trivial. Thus the twisted prime law applies with
the correct main term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LAG PNT Filter
open scoped EndTopology

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (ι : QpBar p ≃+* ℂ)

section Twisted

variable {Y : FRep (QpBar p) (AbsGal F)}

omit [NumberField F] in
theorem tateMult_zero (hs : Y.Simple) (w : ℤ)
    (h : 2 ∣ w → ¬Y.Iso (FRep.tateLine F p (w/2))) : Y.tateMult w = 0 := by
  unfold FRep.tateMult
  split
  next hw => exact (FRep.simple_line _).homDim_zero hs (fun e => h hw e.symm)
  rfl

omit [NumberField F] in
theorem tateMult_one : (1 : FRep (QpBar p) (AbsGal F)).tateMult 0 = 1 := by
  rw [FRep.tateMult, ite_eq_left (dvd_zero _)]
  change (FRep.tateLine F p 0).homDim 1 = 1
  rw [FRep.tateLine_zero]
  exact FRep.simple_one.homDim_self

class GradedInput (γ : ErrorGrade) [PeriodRings] : Prop where
  geo {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (ι : QpBar p ≃+* ℂ) (w : ℤ) :
    X.Simple → X.Geometric → X.HasWeight ι (-w) →
    GradedLaw γ (ideals F)
      (fun v => ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)) (X.tateMult w)

variable [PeriodRings] (γ : ErrorGrade) [GradedInput γ]

theorem twisted_no_tate (w : ℤ) (hs : Y.Simple) (hg : Y.Geometric)
    (hw : Y.HasWeight ι (-w)) (h : 2 ∣ w → ¬Y.Iso (FRep.tateLine F p (w/2))) :
    GradedLaw γ (ideals F)
      (fun v => ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (Y.aFrobTrace v)) 0 := by
  simpa only [tateMult_zero hs _ h, Nat.cast_zero] using
    GradedInput.geo (γ := γ) ι w hs hg hw

include ι in
theorem twisted_one [GeoAPI] : GradedLaw γ (ideals F) 1 1 := by
  change GradedLaw γ _ (fun _ => 1) _
  simpa [tateMult_one, FRep.aFrobTrace] using
    GradedInput.geo (F := F) (γ := γ) ι 0 FRep.simple_one FRep.geometric_one
      (by simpa using FRep.hasWeight_one)

end Twisted

variable {I : Type}

omit [NumberField F] in
private theorem map_back (Y : FRep (QpBar p) (AbsGal F)) :
    ((Y.map ι.toRingHom).map ι.symm.toRingHom).Iso Y := by
  refine (Y.map_map ..).trans ?_
  have he : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ :=
    RingHom.ext (fun x => ι.symm_apply_apply x)
  rw [he]
  exact Y.map_id

omit [NumberField F] in
private theorem trace_map (Z : FRep ℂ (AbsGal F)) (g : AbsGal F) :
    ι ((Z.map ι.symm.toRingHom).char g) = Z.char g := by
  rw [FRep.char_map]
  exact ι.apply_symm_apply _

variable [PeriodRings] [GeoAPI]

private theorem Word.descend {X : I → FRep (QpBar p) (AbsGal F)}
    {w : I → ℤ} (hg : ∀ i, (X i).Geometric) (hw : ∀ i, (X i).HasWeight ι (-w i))
    {b : ℤ} {Z : FRep ℂ (AbsGal F)}
    (h : Word (fun i => (X i).map ι.toRingHom) w b Z) :
    (Z.map ι.symm.toRingHom).Geometric ∧ (Z.map ι.symm.toRingHom).HasWeight ι (-b) := by
  induction h with
  | one =>
    rw [(FRep.map_one_iso _).geometric_iff, (FRep.map_one_iso _).hasWeight_iff, neg_zero]
    exact ⟨FRep.geometric_one, FRep.hasWeight_one⟩
  | block i =>
    rw [(map_back ι _).geometric_iff, (map_back ι _).hasWeight_iff]
    exact ⟨hg i, hw i⟩
  | tensor _ _ ha hb =>
    rw [(FRep.map_tensor_iso ..).geometric_iff, (FRep.map_tensor_iso ..).hasWeight_iff, neg_add]
    exact ⟨ha.1.tensor hb.1, ha.2.tensor hb.2⟩
  | dual _ ha =>
    rw [(FRep.map_dual_iso ..).geometric_iff, (FRep.map_dual_iso ..).hasWeight_iff]
    exact ⟨ha.1.dual, ha.2.dual⟩
  | embeds _ e ha =>
    exact ⟨ha.1.of_embeds (e.map _), ha.2.of_embeds (e.map _)⟩

variable (γ : ErrorGrade) [GradedInput γ] [BlockPurity] [Finite I]

private theorem law_of_lift
    {X : I → FRep (QpBar p) (AbsGal F)}
    (hg : ∀ i, (X i).Geometric) (hs : ∀ i, (X i).Simple)
    {K : Subgroup (G1 (compared ι X) none)}
    (k : FinPlace F → K)
    (hk : ∀ᶠ v in cofinite, Represents (weights X) v.q v.aFrob (k v))
    {P : FRep ℂ K} (hn : P.char ≠ 1)
    {b : ℤ} {Z : FRep ℂ (AbsGal F)}
    (h : LiftProperties (weights X) P b Z) :
    GradedLaw γ (ideals F) (P.char ∘ k) 0 := by
  have hg' : ∀ i, (withTate X i).Geometric
    | none => FRep.geometric_tateLine _
    | some i => hg i
  let Y := Z.map ι.symm.toRingHom
  have simple : Y.Simple := h.simple.map _
  obtain ⟨geom, wt⟩ := Word.descend ι hg' (withTate_hasWeight ι hg hs) h.word
  have not_tate (m : ℤ) (e : Y.Iso (FRep.tateLine F p m)) : False := by
    apply hn
    refine h.tate m fun g => ?_
    rw [← trace_map ι Z g, Units.val_zpow_eq_zpow_val, ν_compared, e.char,
        FRep.tateLine, FRep.char_line, ← map_zpow₀]
    simp [cycloPow, cycloPowOver_apply']
  refine (twisted_no_tate ι γ b simple geom wt (fun _ => not_tate _)).congr ?_
  filter_upwards [hk] with v hv
  have hp : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [Function.comp_apply, h.trace _ hp _ _ hv, FRep.aFrobTrace, trace_map]

theorem prove_jointEstimate [CompactAPI] [CompactGeneration] : JointEstimateWith γ := by
  intro E _ _ l _ J _ σ X hg hs K hK s hs' _ k hk
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hc := centered_compared σ hg hs
  refine fixedCharacterLaw_of_simple hs' k (twisted_one σ γ) (fun P hps hpc hn => ?_)
  obtain ⟨b, Z, h⟩ := hc.lift (hc.form hK) hpc hps
  exact law_of_lift σ γ hg hs k ((eventually_mem_set.mpr hs').mono hk) hn h

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
